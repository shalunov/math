import B2CutReads
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

variable {i j n d e y₀ y₁ D₀ D₁ J δ : V.obj} {r : Bool}
variable {I E G σ μ ℬ ℛ χ Z₀ Δ : V.obj}
open IU13B1.Large
variable {κ ξ₀ ν₀ Y₀ Z₁ D₂ R₀ J₀ P₀ e₀ : V.obj}
variable {s₀ : SharpTruthFrame V X B} {g₀ : V.obj} {a₀ b₀ i₀ t₀ j₀ : Nat}

def readsMark (V : ZFCModel.{0}) (e k S g : V.obj) (i : Nat) :=
  V.atPair S (sharpProgramCode V e k i) g

theorem cutProgram.atomic (p : cutProgram V P e k) (s : markedFrame V s₀)
    (a : V.mem g₀ s₀.E) (i : Nat) :
    sharpAtomic V s₀.EL s₀.ER s₀.ML s₀.MR s₀.Mk B (sharpProgramCode V e k i) g₀ ↔
    (i = 6 ∧ V.mem (V.app g₀ V.empty) (V.app g₀ (V.succ V.empty))) ∨
      (i = 5 ∧ V.mem (V.app g₀ V.empty) B) := by
  obtain ⟨_,_,el,_,ml,mr,mk,_,_,_⟩ := p.valid s
  have m := s₀.env _ a
  have j := (m.2 _ V.laws.infinity.1.1).2
  have l := (m.2 _ (V.laws.infinity.1.2 _ V.laws.infinity.1.1)).2
  have r := p.atom s i 0 el
  have u := p.atom s i 2 ml
  have v := p.atom s i 3 mr
  have z := p.atom s i 4 mk
  simp [cutSlots] at r u v z
  constructor
  · rintro (⟨_,_,_,b,_⟩|⟨_,_,x,y,b,c,d,f,q⟩|⟨_,x,b,c,d⟩)
    · exact (r _ b).elim
    · obtain ⟨ii,rfl⟩ := (u _).mp b
      obtain ⟨_,rfl⟩ := (v _).mp c
      left
      refine ⟨ii,?_⟩
      change V.mem (V.app g₀ (sharpTag V 0)) (V.app g₀ (sharpTag V 1))
      rwa [map_at m d,map_at m f]
    obtain ⟨ii,rfl⟩ := (z _).mp b
    right
    refine ⟨ii,?_⟩
    change V.mem (V.app g₀ (sharpTag V 0)) B
    rwa [map_at m c]
  rintro (⟨ii,q⟩|⟨ii,q⟩)
  · exact .inr (.inl ⟨_,_,_,_,(u _).mpr ⟨ii,rfl⟩,(v _).mpr ⟨ii,rfl⟩,j,l,q⟩)
  exact .inr (.inr ⟨_,_,(z _).mpr ⟨ii,rfl⟩,j,q⟩)

theorem cutProgram.leaf (p : cutProgram V P e k) (s : markedFrame V s₀)
    (a : V.mem g₀ s₀.E) (i : Nat) (h : i = 3 ∨ i = 5 ∨ i = 6) :
    readsMark V e k s₀.S g₀ i ↔
    (i = 6 ∧ V.mem (V.app g₀ V.empty) (V.app g₀ (V.succ V.empty))) ∨
      (i = 5 ∧ V.mem (V.app g₀ V.empty) B) := by
  refine Iff.trans (sharp_root_atomic_truth s₀ (p.valid s) ?_ (p.code s i) a) (p.atomic s a i)
  intro t z v u
  obtain ⟨x,y,b,r,rfl,j,_⟩ := (p.tags _ _ _).mp u
  obtain rfl := sharp_tag_injective V j
  have j : x = 5 ∨ x = 6 ∨ x = 7 := z.imp (fun a => sharp_tag_injective V a)
    (Or.imp (fun a => sharp_tag_injective V a) (fun a => sharp_tag_injective V a))
  simp [cutSlots] at r
  omega


end IU13B2.Dyadic.InternalTree.Loom
