//! `lupum.loup`: deterministic routing, flow-control, lease, and episode primitives.

use lupum::loup::{
    DeliveryMode, DualLaneCredits as CoreDualLaneCredits,
    HysteresisWatermarks as CoreHysteresisWatermarks, Lane,
};
use pyo3::{exceptions::PyValueError, prelude::*};

use crate::{
    convert::{extract_or, extract_u32, extract_u64, value_err},
    types::{EpisodeRecord, LeaseToken, RouteDecision, RouteTarget, RoutingPolicy, VerifierSignal},
};

fn parse_lane(raw: &str) -> PyResult<Lane> {
    match raw {
        "control" => Ok(Lane::Control),
        "data" => Ok(Lane::Data),
        _ => Err(PyValueError::new_err(format!(
            "unknown lane {raw:?}; expected 'control' or 'data'"
        ))),
    }
}

fn parse_delivery_mode(raw: &str) -> PyResult<DeliveryMode> {
    match raw {
        "live_push" => Ok(DeliveryMode::LivePush),
        "cold_replay" => Ok(DeliveryMode::ColdReplay),
        _ => Err(PyValueError::new_err(format!(
            "unknown delivery mode {raw:?}; expected 'live_push' or 'cold_replay'"
        ))),
    }
}

fn delivery_mode_name(mode: DeliveryMode) -> &'static str {
    match mode {
        DeliveryMode::LivePush => "live_push",
        DeliveryMode::ColdReplay => "cold_replay",
    }
}

/// Separate data and control credit pools guaranteeing control-lane non-starvation.
#[pyclass(module = "lupum.loup")]
struct DualLaneCredits {
    inner: CoreDualLaneCredits,
}

#[pymethods]
impl DualLaneCredits {
    #[new]
    fn new(control: &Bound<'_, PyAny>, data: &Bound<'_, PyAny>) -> PyResult<Self> {
        let control = extract_u32(control, "control")?;
        let data = extract_u32(data, "data")?;
        let inner = CoreDualLaneCredits::new(data, control).map_err(value_err)?;
        Ok(Self { inner })
    }

    #[getter]
    fn control(&self) -> u32 {
        self.inner.control_credits()
    }

    #[getter]
    fn data(&self) -> u32 {
        self.inner.data_credits()
    }

    /// Consumes `amount` credits atomically: either all are deducted or none.
    #[pyo3(signature = (lane, amount=None))]
    fn consume(&mut self, lane: &str, amount: Option<&Bound<'_, PyAny>>) -> PyResult<()> {
        let lane = parse_lane(lane)?;
        let amount = extract_or(amount, "amount", 1, extract_u32)?;
        let available = match lane {
            Lane::Control => self.inner.control_credits(),
            Lane::Data => self.inner.data_credits(),
        };
        if amount > available {
            return Err(PyValueError::new_err(format!(
                "{lane:?} lane has {available} credits, cannot consume {amount}"
            )));
        }
        for _ in 0..amount {
            self.inner.consume(lane).map_err(value_err)?;
        }
        Ok(())
    }

    fn grant(&mut self, lane: &str, amount: &Bound<'_, PyAny>) -> PyResult<()> {
        let lane = parse_lane(lane)?;
        let amount = extract_u32(amount, "amount")?;
        self.inner.grant(lane, amount);
        Ok(())
    }

    fn __repr__(&self) -> String {
        format!(
            "DualLaneCredits(control={}, data={})",
            self.inner.control_credits(),
            self.inner.data_credits()
        )
    }
}

/// Strictly separated watermarks (`low_lag < high_lag`) preventing live/cold thrashing.
#[pyclass(frozen, module = "lupum.loup")]
struct HysteresisWatermarks {
    inner: CoreHysteresisWatermarks,
}

#[pymethods]
impl HysteresisWatermarks {
    #[new]
    fn new(low_lag: &Bound<'_, PyAny>, high_lag: &Bound<'_, PyAny>) -> PyResult<Self> {
        let low_lag = extract_u64(low_lag, "low_lag")?;
        let high_lag = extract_u64(high_lag, "high_lag")?;
        let inner = CoreHysteresisWatermarks::new(low_lag, high_lag).map_err(value_err)?;
        Ok(Self { inner })
    }

    #[getter]
    fn low_lag(&self) -> u64 {
        self.inner.low_lag()
    }

    #[getter]
    fn high_lag(&self) -> u64 {
        self.inner.high_lag()
    }

    fn transition(&self, current_mode: &str, lag: &Bound<'_, PyAny>) -> PyResult<&'static str> {
        let current = parse_delivery_mode(current_mode)?;
        let lag = extract_u64(lag, "lag")?;
        Ok(delivery_mode_name(self.inner.transition(current, lag)))
    }

    fn __repr__(&self) -> String {
        format!(
            "HysteresisWatermarks(low_lag={}, high_lag={})",
            self.inner.low_lag(),
            self.inner.high_lag()
        )
    }
}

/// Populates `lupum._native.loup`.
pub(crate) fn register(module: &Bound<'_, PyModule>) -> PyResult<()> {
    module.add_class::<DualLaneCredits>()?;
    module.add_class::<HysteresisWatermarks>()?;
    module.add_class::<LeaseToken>()?;
    module.add_class::<RouteTarget>()?;
    module.add_class::<RouteDecision>()?;
    module.add_class::<RoutingPolicy>()?;
    module.add_class::<VerifierSignal>()?;
    module.add_class::<EpisodeRecord>()?;
    Ok(())
}
