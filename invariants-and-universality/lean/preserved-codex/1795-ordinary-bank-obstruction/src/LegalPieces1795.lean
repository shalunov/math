import SparseSupports1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {n S₀ F₀ A₀ Z₀ R₀ bank T t x₀ y₀ b a U₀ W W₀ E δ ν β h f F P₀ : S.{u}}
  {k : ℕ} {D₀ : DomainsOn V O Θ K}

def Piece (V n Θ S₀ T w d : S.{u}) :=
  (∀ i ∈ d, ∀ j ∈ d, i.Equiv j) ∨
  ∃ x ∈ S₀, ∃ y ∈ V, pairSet x y ∈ T ∧ w ∉ y ∧ ∀ t ∈ d, ∃ i ∈ n, Deletion V n Θ x i t

/-- Pieces on the support of one block. -/
def Packing (V n Θ S₀ T w s π : S.{u}) :=
  (∀ d ∈ π, Normalize.sub d s ∧ Piece V n Θ S₀ T w d) ∧
    ∀ d ∈ π, ∀ e ∈ π, ∀ i ∈ d, i ∈ e → d.Equiv e

def Covers (s π : S.{u}) := ∀ i ∈ s, ∃ d ∈ π, i ∈ d

theorem pieceD {a b : A → S.{u}} (ht : Θ ∈ V) (hn : Ordinary.T c R x)
    (hs : Ordinary.T c R y) (hf : Ordinary.T c R z)
    (hw : Ordinary.T c R a) (hd : Ordinary.T c R b) :
    D c R (fun r => Piece V (x r) Θ (y r) (z r) (a r) (b r)) :=
  (hd.all (hd.wk.all ((var c).wk.eq (var c)))).or
    (hs.some (((hf.wk.wk.edge (var c).wk (var c)).and
      ((hw.wk.wk.mem (var c)).neg.and (hd.wk.wk.all (hn.wk.wk.wk.some
        (deletionD hn.wk.wk.wk.wk (con c ht) (var c).wk.wk.wk (var c)
          (var c).wk))))).existsV))

theorem packingD {a b d : A → S.{u}} (ht : Θ ∈ V) (hn : Ordinary.T c R x)
    (hs : Ordinary.T c R y) (hf : Ordinary.T c R z) (hw : Ordinary.T c R a)
    (hu : Ordinary.T c R b) (hp : Ordinary.T c R d) :
    D c R (fun r => Packing V (x r) Θ (y r) (z r) (a r) (b r) (d r)) :=
  (hp.all ((subD (var c) hu.wk).and
    (pieceD ht hn.wk hs.wk hf.wk hw.wk (var c)))).and
      (hp.all (hp.wk.all ((var c).wk.all
        (((var c).mem (var c).wk).imp ((var c).wk.wk.eq (var c).wk)))))

theorem packings (c : Frame V m) {w s : S.{u}} (ht : Θ ∈ V) (hn : n ∈ V)
    (hs : S₀ ∈ V) (hf : T ∈ V) (hw : w ∈ V) (hu : s ∈ V) :
    ∃ B ∈ V, ∀ π, π ∈ B ↔ π ∈ V ∧ Packing V n Θ S₀ T w s π := by
  obtain ⟨P,hp,p⟩ := c.power hu
  obtain ⟨Q,hq,q⟩ := c.power hp
  obtain ⟨B,hb,r⟩ := separate c hq (Packing V n Θ S₀ T w s)
    (packingD ht (con c hn) (con c hs) (con c hf) (con c hw) (con c hu) (var c))
  refine ⟨B,hb,fun π => ?_⟩
  rw [r]
  refine ⟨fun h => ⟨c.down hq h.1,h.2⟩,fun h => ⟨(q _ h.1).mpr ?_,h.2⟩⟩
  exact PSet.subset_iff.mpr (fun _ u => (p _ (c.down h.1 u)).mpr
    (PSet.subset_iff.mpr (h.2.1 _ u).1))

theorem partitions (c : Frame V m) {w s : S.{u}} (ht : Θ ∈ V) (hn : n ∈ V)
    (hs : S₀ ∈ V) (hf : T ∈ V) (hw : w ∈ V) (hu : s ∈ V) :
    ∃ B ∈ V, ∀ π, π ∈ B ↔ (π ∈ V ∧ Packing V n Θ S₀ T w s π) ∧ Covers s π := by
  obtain ⟨B,hb,r⟩ := packings c ht hn hs hf hw hu
  obtain ⟨C,hC,u⟩ := separate c hb (Covers s)
    ((con c hu).all ((var c).wk.some ((var c).wk.mem (var c))))
  exact ⟨C,hC,fun π => (u _).trans (and_congr (r _) Iff.rfl)⟩

end IU1795.Ordinary.Transport
end
