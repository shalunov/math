import IU17141.Plane
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! From a rotation system to face walks. The face permutation sends a
dart to the successor of its reverse. Faces can traverse bridges twice,
but no face has fewer than three steps on a connected graph of order ≥ 3. -/
namespace PlanarHost
noncomputable section
open SimpleGraph Equiv Finset
open scoped Classical
universe u

namespace Rotation
variable {V : Type u} {G : SimpleGraph V}

/-- The permutation of darts around oriented faces. -/
def around (R : Perm G.Dart) : Perm G.Dart := Dart.symm_involutive.toPerm.trans R

theorem around_apply (R : Perm G.Dart) (d : G.Dart) : around R d = R d.symm := rfl

/-- Face count prior to choosing an enumeration. -/
abbrev Orbits {α : Type u} (S : Perm α) := Quotient (Perm.SameCycle.setoid S)

private theorem orbit_order {α : Type u} [Fintype α] (S : Perm α)
    (m : ℕ) (p : α → Fin m) (hp : Function.Surjective p)
    (eq : ∀ d e, p d = p e ↔ S.SameCycle d e)
    (h₁ : ∀ d, S d ≠ d) (h₂ : ∀ d, S (S d) ≠ d) (f : Fin m) :
    ∃ n : ℕ, 3 ≤ n ∧ ∃ L : Fin n ≃ {d // p d = f},
      ∀ i, (L (faceSucc i)).val = S (L i).val := by
  obtain ⟨d,hd⟩ := hp f
  let s := univ.filter (fun d => p d = f)
  have mem (x : α) : x ∈ s ↔ p x = f := by simp [s]
  have succ (x : α) : p (S x) = p x :=
    (eq _ _).mpr (Perm.sameCycle_apply_left.mpr Perm.SameCycle.rfl)
  have stays (x : α) : S x ∈ s ↔ x ∈ s := by rw [mem,succ,mem]
  have cycle : S.IsCycleOn (s : Set α) := by
    refine ⟨⟨fun x hx => (stays x).mpr hx, S.injective.injOn, ?_⟩,?_⟩
    · intro x hx
      obtain ⟨y,rfl⟩ := S.surjective x
      exact ⟨y,(stays y).mp hx,rfl⟩
    · intro x hx y hy
      exact (eq _ _).mp (((mem x).mp hx).trans ((mem y).mp hy).symm)
  have hmem : d ∈ s := (mem _).mpr hd
  have hge : 3 ≤ s.card := by
    exact two_lt_card_iff.mpr ⟨d,S d,S (S d),hmem, (stays _).mpr hmem,
      (stays _).mpr ((stays _).mpr hmem),(h₁ d).symm,(h₂ d).symm,(h₁ (S d)).symm⟩
  have along (n : ℕ) : p ((S^n) d) = f :=
    ((eq _ _).mpr (Perm.sameCycle_pow_left.mpr Perm.SameCycle.rfl)).trans hd
  let g : Fin s.card → {d // p d = f} := fun i => ⟨(S^i.val) d,along _⟩
  have bij : Function.Bijective g := by
    constructor
    · intro i j hij
      exact Fin.ext (cycle.injOn_pow_apply hmem i.isLt j.isLt (congrArg Subtype.val hij))
    · intro y
      obtain ⟨n,hn,he⟩ := cycle.exists_pow_eq hmem ((mem _).mpr y.property)
      exact ⟨⟨n,hn⟩,Subtype.ext he⟩
  refine ⟨s.card,hge,Equiv.ofBijective g bij,fun i => ?_⟩
  change (S ^ (faceSucc i).val) d = S ((S ^ i.val) d)
  rw [← Perm.mul_apply, ← pow_succ']
  unfold faceSucc
  split
  · rfl
  · rw [show i.val+1 = s.card by omega,cycle.pow_card_apply hmem]
    rfl

theorem enumerate {α : Type u} [Finite α] (S : Perm α)
    (h₁ : ∀ d, S d ≠ d) (h₂ : ∀ d, S (S d) ≠ d) :
    ∃ len : Fin (Nat.card (Orbits S)) → ℕ, (∀ f, 3 ≤ len f) ∧
      ∃ order : (Σ f, Fin (len f)) ≃ α,
        ∀ f i, order ⟨f,faceSucc i⟩ = S (order ⟨f,i⟩) := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite (Orbits S)
  rw [Nat.card_eq_fintype_card]
  let m := Fintype.card (Orbits S)
  let p : α → Fin m := fun x => Fintype.equivFin (Orbits S) (Quotient.mk _ x)
  have hp : Function.Surjective p := (Fintype.equivFin _).surjective.comp Quotient.mk_surjective
  have eq (d e) : p d = p e ↔ S.SameCycle d e := by
    unfold p
    rw [Equiv.apply_eq_iff_eq]
    exact Quotient.eq
  choose n hn L hL using orbit_order S m p hp eq h₁ h₂
  exact ⟨n,hn,(Equiv.sigmaCongrRight L).trans (Equiv.sigmaFiberEquiv p),hL⟩

variable {R : Perm G.Dart}

private theorem short_excluded (hc : G.Connected) (hn : 3 ≤ Nat.card V)
    (hfst : ∀ d, (R d).fst = d.fst)
    (hstar : ∀ d e, d.fst = e.fst → R.SameCycle d e)
    (d : G.Dart) : around R (around R d) ≠ d := by
  intro bad
  have fst (z : G.Dart) : (around R z).fst = z.snd := hfst z.symm
  have hrev : around R d = d.symm := by
    apply Dart.ext
    apply Prod.ext
    · exact fst d
    · exact (fst (around R d)).symm.trans (congrArg (fun x : G.Dart => x.fst) bad)
  have fix : R d = d := by rwa [hrev, around_apply, Dart.symm_symm] at bad
  have fix' : R d.symm = d.symm := hrev
  have step {x y : V} (hxy : G.Adj x y) (hx : x = d.fst ∨ x = d.snd) :
      y = d.fst ∨ y = d.snd := by
    let e : G.Dart := ⟨(x,y),hxy⟩
    rcases hx with h|h
    · have he := (hstar d e h.symm).eq_of_left fix
      exact Or.inr (congrArg (fun z : G.Dart => z.snd) he.symm)
    · have he := (hstar d.symm e h.symm).eq_of_left fix'
      exact Or.inl (congrArg (fun z : G.Dart => z.snd) he.symm)
  have along {x y : V} (w : G.Walk x y) : x = d.fst ∨ x = d.snd → y = d.fst ∨ y = d.snd := by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hx => ih (step h hx)
  have surj : Function.Surjective (fun b : Bool => if b then d.fst else d.snd) := by
    intro y
    obtain ⟨w⟩ := hc d.fst y
    rcases along w (Or.inl rfl) with h|h
    · exact ⟨true,h.symm⟩
    · exact ⟨false,h.symm⟩
  have h := Nat.card_le_card_of_surjective _ surj
  have hb : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  omega

/-- A predicate invariant under face successor and dart reversal is
constant on each star, and thus on the entire connected graph. -/
theorem dual [Finite V] (hc : G.Connected)
    (hstar : ∀ d e, d.fst = e.fst → R.SameCycle d e) (F : FaceSystem G)
    (hnext : ∀ f i, F.order ⟨f,faceSucc i⟩ = R (F.order ⟨f,i⟩).symm) :
    DualConnected F := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  intro P hs hp d e
  have rot (x : G.Dart) : P x ↔ P (R x) := by
    obtain ⟨⟨f,i⟩,hi⟩ := F.order.surjective x.symm
    have h := hp f i
    rw [hnext,hi,Dart.symm_symm] at h
    exact (hs x).trans h
  have star (x y : G.Dart) (h : x.fst = y.fst) : P x ↔ P y := by
    obtain ⟨n,rfl⟩ := (hstar x y h).exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      exact ih.trans (rot _)
  have along {x y : V} (w : G.Walk x y) (p q : G.Dart)
      (hx : p.fst = x) (hy : q.fst = y) : P p ↔ P q := by
    induction w generalizing p with
    | nil => exact star p q (hx.trans hy.symm)
    | @cons u v _ h _ ih =>
      let t : G.Dart := ⟨(u,v),h⟩
      exact (star p t hx).trans ((hs t).trans (ih t.symm rfl hy))
  obtain ⟨w⟩ := hc d.fst e.fst
  exact along w d e rfl rfl

theorem faces_count [Finite V] (hc : G.Connected) (hn : 3 ≤ Nat.card V)
    (R : Perm G.Dart) (hfst : ∀ d, (R d).fst = d.fst)
    (hstar : ∀ d e, d.fst = e.fst → R.SameCycle d e) :
    ∃ F : FaceSystem G, F.count = Nat.card (Orbits (around R)) ∧
      (∀ f i, F.order ⟨f,faceSucc i⟩ = R (F.order ⟨f,i⟩).symm) ∧ DualConnected F := by
  have : Finite G.Dart := Finite.of_injective _ Dart.toProd_injective
  have : Nontrivial V := by
    let := Fintype.ofFinite V
    by_contra! h
    rw [Nat.card_eq_fintype_card] at hn
    have hl := Fintype.card_le_one_iff_subsingleton.mpr h
    omega
  obtain ⟨v⟩ := hc.nonempty
  obtain ⟨w,hvw⟩ := hc.preconnected.exists_adj_of_nontrivial v
  let d : G.Dart := ⟨(v,w),hvw⟩
  have hm : 0 < Nat.card (Orbits (around R)) := Finite.card_pos_iff.mpr ⟨Quotient.mk _ d⟩
  have h₁ (e : G.Dart) : around R e ≠ e := by
    intro h
    exact e.snd_ne_fst ((hfst e.symm).symm.trans (congrArg (fun z : G.Dart => z.fst) h))
  obtain ⟨n,hn',L,hL⟩ := enumerate (around R) h₁ (short_excluded hc hn hfst hstar)
  have hnext (f i) : (L ⟨f,i⟩).snd = (L ⟨f,faceSucc i⟩).fst := by
    rw [hL]
    exact (hfst (L ⟨f,i⟩).symm).symm
  let F : FaceSystem G := ⟨_,hm,n,hn',L,hnext⟩
  exact ⟨F,rfl,hL,dual hc hstar F hL⟩

end Rotation

/-- The face system induced by the cyclic orders at the vertices. -/
theorem rotationFaces {V : Type u} {G : SimpleGraph V} [Finite V] (hc : G.Connected)
    (hn : 3 ≤ Nat.card V) (R : Perm G.Dart) (hfst : ∀ d, (R d).fst = d.fst)
    (hstar : ∀ d e, d.fst = e.fst → R.SameCycle d e) :
    ∃ F : FaceSystem G, (∀ f i, F.order ⟨f,faceSucc i⟩ = R (F.order ⟨f,i⟩).symm) ∧
      DualConnected F := by
  obtain ⟨F,_,h⟩ := Rotation.faces_count hc hn R hfst hstar
  exact ⟨F,h⟩

end
end PlanarHost
