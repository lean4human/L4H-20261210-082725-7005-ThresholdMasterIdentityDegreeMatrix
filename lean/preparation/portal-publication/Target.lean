import Mathlib

/-!
Manna–Mandal–Tura, arXiv:2610.22838v1, Conjecture 13.9,
specialized to the diagonal degree matrix.
The creation model follows TrureTuring revision
1161e97e2525bf5f234321685d4420c8c52f30a4 (Apache-2.0).
-/

open SimpleGraph

/-- The index counts the additions after the initial vertex. -/
inductive ThresholdMasterIdentity.Creation : ℕ → Type
  | singleton : ThresholdMasterIdentity.Creation 0
  | adjoin {n : ℕ} (universal : Bool) (previous : ThresholdMasterIdentity.Creation n) :
      ThresholdMasterIdentity.Creation (n + 1)

/-- Put the new vertex at zero and shift the previous labels. -/
def ThresholdMasterIdentity.extend {n : ℕ} (b : Bool)
    (G : SimpleGraph (Fin n)) : SimpleGraph (Fin (n + 1)) where
  Adj := Fin.cases (Fin.cases False (fun _ => b = true))
    (fun i => Fin.cases (b = true) (G.Adj i))
  symm := by
    constructor
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;>
      refine Fin.cases ?_ (fun j => ?_) j
    · exact id
    · exact id
    · exact id
    · exact G.symm.symm i j
  loopless := by
    constructor
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact id
    · exact G.irrefl

def ThresholdMasterIdentity.Creation.graph :
    {n : ℕ} → ThresholdMasterIdentity.Creation n → SimpleGraph (Fin (n + 1))
  | _, .singleton => ⊥
  | _, .adjoin b c => ThresholdMasterIdentity.extend b c.graph

def ThresholdMasterIdentity.isThreshold {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (c : ThresholdMasterIdentity.Creation n), Nonempty (G ≃g c.graph)

/-- The real characteristic roots counted with algebraic multiplicities. -/
noncomputable def ThresholdMasterIdentity.degreeSpectrum {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℝ :=
  (G.degMatrix ℝ).charpoly.roots

def ThresholdMasterIdentity.allOnes (V : Type) : Matrix V V ℝ :=
  Matrix.of fun _ _ => 1

def wishpool_target_prop : Prop :=
  ((∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ThresholdMasterIdentity.isThreshold G → G.Connected →
        ∀ x ∈ ThresholdMasterIdentity.degreeSpectrum G, ∃ z : ℤ, x = (z : ℝ)) ∧
    (∀ (V W : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj],
      ThresholdMasterIdentity.isThreshold G → G.Connected →
        ThresholdMasterIdentity.isThreshold H → H.Connected →
          ThresholdMasterIdentity.degreeSpectrum G = ThresholdMasterIdentity.degreeSpectrum H →
            Nonempty (G ≃g H))) ↔
    (∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ThresholdMasterIdentity.isThreshold G → G.Connected →
        ∃ α β γ : ℝ, G.degMatrix ℝ =
          α • G.lapMatrix ℝ + β • ThresholdMasterIdentity.allOnes V +
            γ • (1 : Matrix V V ℝ))
