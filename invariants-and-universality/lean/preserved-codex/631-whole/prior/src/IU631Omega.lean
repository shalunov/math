import IU631Transfer

open IU823
open ZFSet (pair)
open InvariantsUniversality.Chapter6.Thinning (E0)
noncomputable section
namespace IU631
open scoped Classical
set_option maxHeartbeats 1000000
universe u v
variable {M : U} {Z : TransitiveZF M} {α : Type u} {β : Type v}
variable {A : Box Z α} {B : Box Z β} {n : ℕ}

variable {κ : Ordinal.{0}} {h : κ.toZFSet ∈ M} {b : Tag κ → ℕ} {w : U}

abbrev omega := Ordinal.omega0.{0}

theorem omegaMem (Z : TransitiveZF M) : omega.toZFSet ∈ M := by
  have e : omega.toZFSet = om := by
    ext t
    rw [Ordinal.mem_toZFSet_iff,om,ZFSet.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ha
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,Ordinal.natCast_lt_omega0 n,rfl⟩
  rw [e]
  exact Z.omega

def numTag (i : ℕ) : Tag omega := ⟨i,Ordinal.natCast_lt_omega0 i⟩

theorem numInj : Function.Injective numTag := by
  intro i j h
  exact IU1082.nat_injective (congrArg (fun x : Tag omega => x.val.toZFSet) h)

theorem singletonV (B : Box Z β) : V B (fun y => ({B.c y} : U)) := by
  apply (finiteRange (ι:=Unit) B (g:=fun x _ => x) (fun _ => V.self B)).congr
  intro x
  ext t
  simp [eq_comm]

theorem omegaCriterion (Z : TransitiveZF M) (hn : 3 ≤ n) :
    ∃ f, Criterion Z (omegaMem Z) n (fun _ => 0) f := by
  let h := omegaMem Z
  let B := K Z h
  let I := Input Z h n
  let T := vec B n
  let R := fun a : RealM M × (Fin n → Tag omega) => fun y => (C Z).c a.1 = ({B.c y} : U)
  have rd : D (I.prod B) (fun a => R a.1 a.2) :=
    ((V.fst (C Z) T).up B).eq ((singletonV B).comp (r:=Prod.snd) (V.snd I B))
  have dom : D I (fun a => H (fun _ => 0) a.2) :=
    hd (A:=I) (s:=fun a => a.2) (n:=n) (h:=h) (b:=fun _ => 0)
      (Num.const 0) (fun i => (entry B i).comp (r:=Prod.snd) (V.snd (C Z) T))
  have val : V I (TestCode Z h) :=
    (V.fst (C Z) T).pairing ((bagV B n).comp (r:=Prod.snd) (V.snd (C Z) T))
  have ext (a z : RealM M × (Fin n → Tag omega)) (_ : H (fun _ => 0) a.2)
      (_ : H (fun _ => 0) z.2) (e : TestCode Z h a = TestCode Z h z) (y : Tag omega) :
      R a y ↔ R z y := by
    unfold R
    rw [(ZFSet.pair_injective e).1]
  have uniq (a : RealM M × (Fin n → Tag omega)) (_ : H (fun _ => 0) a.2)
      (y z : Tag omega) (hy : R a y) (hz : R a z) : y = z := by
    have e : ({B.c y} : U) = {B.c z} := hy.symm.trans hz
    apply ki Z h
    exact ZFSet.mem_singleton.mp (e ▸ (show B.c y ∈ ({B.c y} : U) by simp))
  obtain ⟨f,hf,r⟩ := totalize (R:=R) dom val (ki Z h) (numTag 0) rd ext uniq
  refine ⟨f,hf,?_⟩
  intro S hs y
  obtain ⟨e,_,i,rfl⟩ := hs
  let s := Finset.univ.image (fun j : Fin n => e (numTag j.val))
  have ec : s.card = n := by
    unfold s
    have inj : Function.Injective (fun j : Fin n => e (numTag j.val)) := i.comp (numInj.comp Fin.val_injective)
    rw [Finset.card_image_of_injective _ inj]
    simp
  let u := s.orderEmbOfFin ec
  have hg : H (fun _ => 0) (⇑u) :=
    ⟨u.strictMono,Fin.castLE hn,Fin.castLE_injective hn,fun _ => rfl⟩
  have sub (j) : u j ∈ Set.range e := by
    obtain ⟨k,_,eq⟩ := Finset.mem_image.mp (s.orderEmbOfFin_mem ec j)
    exact ⟨_,eq⟩
  obtain ⟨k,hk⟩ := Ordinal.lt_omega0.mp y.property
  let bits := fun i : ℕ => decide (i = k)
  have hx : IU1082.real bits = ({B.c y} : U) := by
    have eq : B.c y = IU1082.nat k := congrArg Ordinal.toZFSet hk
    rw [eq]
    ext t
    simp [IU1082.real,bits,eq_comm]
  let x : RealM M := ⟨bits,by rw [hx]; exact Z.basic.singleton (B.mem y)⟩
  exact ⟨x,⇑u,hg,sub,r (x,⇑u) hg y hx⟩
end IU631
