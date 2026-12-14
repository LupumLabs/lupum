import {
  type ClaimCone,
  type ClaimEvaluation,
  type EvidenceStatus,
  type ImpactReport,
  type ProjectEvaluation,
  type SorryBlocker,
  type UnreachedReport,
  Workspace,
} from "../index.js";

export function typecheckApi(root: string): {
  ev: ProjectEvaluation;
  evidence: EvidenceStatus;
  claim: ClaimEvaluation;
  impact: ImpactReport;
  cone: ClaimCone;
  unreached: UnreachedReport;
  blockers: SorryBlocker[];
  cmd: string;
} {
  const ws = Workspace.open(root);
  const _rootPath: string = ws.root;
  const _projects: string[] = ws.projects();
  const pinJson: string = ws.pinJson("marcellus");

  const ev = ws.load("marcellus", { pointerWidth: 64 });
  const _ev2 = ws.load("marcellus");
  const _width: number | null = ev.pointerWidth;
  const _relied: string[] = ev.reliedOn("audit");
  const _unsettled: string[] = ev.unsettledLean();

  const evidence = ev.evidenceStatus(ev.evidence[0]);
  const claim = ev.claimStatus(ev.claims[0]);
  const impact = ev.impact(pinJson);
  const cone = ev.cone(ev.claims[0]);
  const unreached = ev.unreached();
  const blockers = ev.blockers();
  const cmd = ev.checkCommand(ev.evidence, { root });

  void _rootPath;
  void _projects;
  void _ev2;
  void _width;
  void _relied;
  void _unsettled;

  return { ev, evidence, claim, impact, cone, unreached, blockers, cmd };
}
