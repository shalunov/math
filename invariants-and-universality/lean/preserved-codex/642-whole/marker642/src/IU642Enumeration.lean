import IU642Domains

open IU16410
noncomputable section
namespace IU823FO.CM642
universe u v
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}


def threeSet (M : Model.{u}) (a b c : M.obj) :=
  M.sUnion (M.pair (M.pair a a) (M.pair b c))

theorem mem_threeSet (M : Model.{u}) (a b c x : M.obj) :
    M.mem x (threeSet M a b c) ↔ x = a ∨ x = b ∨ x = c := by
  rw [threeSet,M.union_spec]
  constructor
  · rintro ⟨y,h,k⟩
    rcases (M.pair_spec _ _ _).mp h with rfl|rfl
    · exact .inl (((M.pair_spec _ _ _).mp k).elim id id)
    exact .inr ((M.pair_spec _ _ _).mp k)
  rintro (h|h)
  · exact ⟨_,(M.pair_spec _ _ _).mpr (.inl rfl),(M.pair_spec _ _ _).mpr (.inl h)⟩
  exact ⟨_,(M.pair_spec _ _ _).mpr (.inr rfl),(M.pair_spec _ _ _).mpr h⟩

theorem lessThree (i : N M) :
    i < threeN M ↔ i = 0 ∨ i = 1 ∨ i = S 1 := by
  change i < S (S 1) ↔ _
  rw [ltS]
  constructor
  · rintro (e|e)
    · exact .inr (.inr e)
    rcases ltS.mp e with g|g
    · exact .inr (.inl g)
    exact .inl (anti (ltS.mp g) (zle _))
  rintro (rfl|rfl|rfl)
  · exact zle _
  · exact le_of_lt (next _)
  exact refl _

def enum3 (M : Model.{u}) (a b c : M.obj) :=
  threeSet M (M.ordered (0 : N M).v a) (M.ordered (1 : N M).v b)
    (M.ordered (S (1 : N M)).v c)

theorem enum3_mem (M : Model.{u}) (a b c : M.obj) (i : N M) (x : M.obj) :
    M.atPair (enum3 M a b c) i.v x ↔
      (i=0 ∧ x=a) ∨ (i=1 ∧ x=b) ∨ (i=S 1 ∧ x=c) := by
  rw [Sets.atPair,enum3,mem_threeSet]
  constructor
  · rintro (h|h|h) <;> obtain ⟨k,t⟩ := op_inj (M:=M) h <;>
      first | exact .inl ⟨N.ext k,t⟩ | exact .inr (.inl ⟨N.ext k,t⟩) | exact .inr (.inr ⟨N.ext k,t⟩)
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp

theorem enum3_read (M : Model.{u}) (a b c : M.obj) :
    let t := enum3 M a b c
    read M t (0 : N M).v = a ∧ read M t (1 : N M).v = b ∧ read M t (S (1 : N M)).v = c := by
  have v1 : S (1 : N M) ≠ 1 := ne_of_gt (next _)
  have v0 : S (1 : N M) ≠ 0 := sn _
  refine ⟨?_,?_,?_⟩ <;> unfold read <;> apply pick_spec <;> intros <;>
    simp_all [enum3_mem,Ne.symm nz,Ne.symm v0,Ne.symm v1]

theorem enumeration {B U : M.obj} (h : Triples M B U) :
    ∃ t, Ordered3 M B t ∧ tupleSet M t = U := by
  obtain ⟨sub,a,b,c,ab,ac,bc,e⟩ := h
  let t := enum3 M a b c
  obtain ⟨u,v,w⟩ := enum3_read M a b c
  refine ⟨t,⟨?_,?_,?_⟩,?_⟩
  · intro i hi
    apply sub; rw [e]
    rcases (lessThree i).mp hi with rfl|rfl|rfl
    · exact .inl u
    · exact .inr (.inl v)
    exact .inr (.inr w)
  · intro i j hi hj
    rcases (lessThree i).mp hi with rfl|rfl|rfl <;>
      rcases (lessThree j).mp hj with rfl|rfl|rfl <;>
      simp [t,u,v,w,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  · intro z
    unfold enum3 at u v w
    rw [show t = threeSet M (M.ordered (0 : N M).v a) (M.ordered (1 : N M).v b) (M.ordered (S (1 : N M)).v c) from rfl,mem_threeSet]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,(lessThree _).mpr (.inl rfl),by rw [u]⟩
      · exact ⟨1,(lessThree _).mpr (.inr (.inl rfl)),by rw [v]⟩
      exact ⟨S 1,(lessThree _).mpr (.inr (.inr rfl)),by rw [w]⟩
    rintro ⟨i,hi,rfl⟩
    rcases (lessThree i).mp hi with rfl|rfl|rfl <;> simp [u,v,w]
  have k : TupleRange M t U := by
    intro x; rw [e]
    simp only [t,enum3_mem]
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ⟨0,.inl ⟨rfl,rfl⟩⟩
      · exact ⟨1,.inr (.inl ⟨rfl,rfl⟩)⟩
      exact ⟨S 1,.inr (.inr ⟨rfl,rfl⟩)⟩
    rintro ⟨i,(⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩)⟩ <;> simp
  exact pick_spec k (fun z hz => M.ext _ _ fun x => (hz x).trans (k x).symm)
end IU823FO.CM642
