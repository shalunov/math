import IU13BMountBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}


namespace Bank
open Calculus
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}
variable {m : Nat} {p₁ p₂ q₁ q₂ : Pred M}
variable {b₀ : Book M X Y m U V K}

def TrueAt (M : ZFCModel.{0}) (Z : M.obj) (p q : Pred M) :=
  ∀ v, (∀ i : Nat, i < 8 → M.mem (v i) Z) → (p Z v ↔ q Z v)

theorem replace (c : codes M (num M m) X U) (hi : 8 ≤ m)
    (d : Represents M (num M m) X U D p₁) (h : TrueAt M X p₁ q₁) :
    Represents M (num M m) X U D q₁ := by
  refine ⟨d.1,fun t tu v fit => (d.2 _ tu _ fit).trans (h v ?_)⟩
  intro i hi'
  have a := num_lt M (lt_of_lt_of_le hi' hi)
  rw [←fit _ a]
  exact (((c _).mp tu).2 _ a).1

theorem Wrote.congr (p : Wrote b₀ p₁ p₂) (x : TrueAt M X p₁ q₁)
    (y : TrueAt M Y p₂ q₂) : Wrote b₀ q₁ q₂ := by
  obtain ⟨D,E,a,b,c⟩ := p
  exact ⟨_,_,replace b₀.left b₀.high a x,replace b₀.right b₀.high b y,c⟩

theorem Wrote.imp (p : Wrote b₀ p₁ p₂) (q : Wrote b₀ q₁ q₂) :
    Wrote b₀ (fun Z v => p₁ Z v → q₁ Z v) (fun Z v => p₂ Z v → q₂ Z v) :=
  (p.and q.neg).neg.congr (by intro v _; simp) (by intro v _; simp)

theorem Wrote.iff (p : Wrote b₀ p₁ p₂) (q : Wrote b₀ q₁ q₂) :
    Wrote b₀ (fun Z v => p₁ Z v ↔ q₁ Z v) (fun Z v => p₂ Z v ↔ q₂ Z v) :=
  ((p.imp q).and (q.imp p)).congr (by intro v _; exact iff_iff_implies_and_implies.symm)
    (by intro v _; exact iff_iff_implies_and_implies.symm)

theorem Wrote.all (p : Wrote b₀ p₁ p₂) (i : Nat) (hi : i < 8) :
    Wrote b₀ (fun Z v => ∀ z, M.mem z Z → p₁ Z (Function.update v i z))
      (fun Z v => ∀ z, M.mem z Z → p₂ Z (Function.update v i z)) :=
  (p.neg.some i hi).neg.congr (by intro v _; simp) (by intro v _; simp)

def Records (M : ZFCModel.{0}) (U A i : M.obj) (p : M.obj → Prop) :=
  M.sub A U ∧ ∀ s, M.mem s U → ∀ z, M.atPair s i z → (M.mem s A ↔ p z)

theorem records_iff (c : codes M (num M m) X U) {i : Nat} (h : i < m)
    (p : M.obj → Prop) :
    Records M U A (num M i) p ↔
      Represents M (num M m) X U A (fun _ v => p (v i)) := by
  have a := num_lt M h
  constructor
  · rintro ⟨sub,z⟩
    refine ⟨sub,fun s u v f => ?_⟩
    change M.mem s A ↔ p (v i)
    rw [←f _ a]
    exact z _ u _ (((c _).mp u).2 _ a).2
  rintro ⟨sub,z⟩
  refine ⟨sub,fun s u x f => ?_⟩
  rw [←map_at ((c _).mp u) f]
  exact z _ u (fun j => M.app s (num M j)) (fun _ _ => rfl)

end Bank
end IU13B1.Neeman
