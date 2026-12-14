s/^import Reader.Types$/import ReaderComposition.BeforeTypes/
s/^namespace minerva$/namespace Repair.ReaderBefore\
namespace minerva/
s/kairos\.stamp\.wire\.DecodeError/kairos.stamp.wire.ReaderBeforeStampDecodeError/g
s/metis\.version_vector\.wire\.DecodeError/metis.version_vector.wire.ReaderBeforeVectorDecodeError/g
s/metis\.epoch\.snapshot\.decode\.reader\.CountPreflightError/metis.epoch.snapshot.decode.reader.ReaderBeforeCountPreflightError/g
s/metis\.epoch\.snapshot\.error\.EpochLedgerCollection/metis.epoch.snapshot.error.ReaderBeforeEpochLedgerCollection/g
s/metis\.epoch\.snapshot\.error\.EpochLedgerVectorField/metis.epoch.snapshot.error.ReaderBeforeEpochLedgerVectorField/g
s/metis\.epoch\.snapshot\.error\.EpochLedgerDecodeError/metis.epoch.snapshot.error.ReaderBeforeEpochLedgerDecodeError/g
$a\
\
end Repair.ReaderBefore
