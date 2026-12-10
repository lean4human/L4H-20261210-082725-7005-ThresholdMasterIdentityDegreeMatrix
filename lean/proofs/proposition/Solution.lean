-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraDegreeMatrixRefutation

open SimpleGraph

open private MannaMandalTuraDegreeMatrix.Creation
  MannaMandalTuraDegreeMatrix.Creation.singleton MannaMandalTuraDegreeMatrix.Creation.adjoin
  MannaMandalTuraDegreeMatrix.Creation.graph
  from D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraDegreeMatrixRefutation

private theorem toUpstreamCreation {n : ℕ} (code : ThresholdMasterIdentity.Creation n) :
    ∃ copy : MannaMandalTuraDegreeMatrix.Creation n,
      MannaMandalTuraDegreeMatrix.Creation.graph copy = code.graph := by
  induction code with
  | singleton =>
      exact ⟨MannaMandalTuraDegreeMatrix.Creation.singleton, rfl⟩
  | adjoin bit prior ih =>
      obtain ⟨copy, hcopy⟩ := ih
      exact ⟨MannaMandalTuraDegreeMatrix.Creation.adjoin bit copy,
        congrArg (ThresholdMasterIdentity.extend bit) hcopy⟩

private theorem fromUpstreamCreation {n : ℕ} (code : MannaMandalTuraDegreeMatrix.Creation n) :
    ∃ copy : ThresholdMasterIdentity.Creation n,
      copy.graph = MannaMandalTuraDegreeMatrix.Creation.graph code := by
  induction code with
  | singleton =>
      exact ⟨.singleton, rfl⟩
  | adjoin bit prior ih =>
      obtain ⟨copy, hcopy⟩ := ih
      exact ⟨.adjoin bit copy, congrArg (ThresholdMasterIdentity.extend bit) hcopy⟩

private theorem threshold_iff {V : Type} (G : SimpleGraph V) :
    ThresholdMasterIdentity.isThreshold G ↔ MannaMandalTuraDegreeMatrix.IsThreshold G := by
  unfold ThresholdMasterIdentity.isThreshold MannaMandalTuraDegreeMatrix.IsThreshold
  constructor
  · rintro ⟨n, code, iso⟩
    obtain ⟨copy, hcopy⟩ := toUpstreamCreation code
    exact ⟨n, copy, by simpa only [hcopy] using iso⟩
  · rintro ⟨n, code, iso⟩
    obtain ⟨copy, hcopy⟩ := fromUpstreamCreation code
    exact ⟨n, copy, by simpa only [hcopy] using iso⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, MannaMandalTuraDegreeMatrix.claim, threshold_iff,
    ThresholdMasterIdentity.degreeSpectrum, MannaMandalTuraDegreeMatrix.degreeSpectrum,
    ThresholdMasterIdentity.allOnes, MannaMandalTuraDegreeMatrix.allOnes] using
    MannaMandalTuraDegreeMatrix.not_degreeMatrix_master_identity_criterion
