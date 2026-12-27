import IU631ABase
open IU16410 IU823FO IU633FO Classical
open InvariantsUniversality.Chapter6.InternalJ
noncomputable section
namespace IU631Arbitrary
universe u
variable {M : Model.{u}} {Γ : Type u} {C : Ctx M Γ}
variable {n k : N M} {A B D₀ K P X Y T U R F g f t x y z : M.obj}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000


abbrev zero (M : Model.{u}) := (0 : N M).v
abbrev one (M : Model.{u}) := (1 : N M).v
abbrev two (M : Model.{u}) := (S (1 : N M)).v

theorem first (hn : three M ≤ n) :
    M.mem (zero M) n.v ∧ M.mem (one M) n.v ∧ M.mem (two M) n.v :=
  ⟨tll (trans (next (0 : N M)) (trans (next _) (next _))) hn,
    tll (trans (next (1 : N M)) (next _)) hn,tll (next _) hn⟩

theorem threeCases (h : M.mem x (three M).v) : x = zero M ∨ x = one M ∨ x = two M := by
  rcases (mem_succ M _ _).mp h with h|e
  · rcases (mem_succ M _ _).mp h with h|e
    · rcases (mem_succ M M.empty _).mp h with h|e
      · exact (M.empty_spec _ h).elim
      · exact .inl e
    · exact .inr (.inl e)
  · exact .inr (.inr e)

theorem distinct (hn : three M ≤ n) (a : InjTuple M n A t) :
    read M t (zero M) ≠ read M t (one M) ∧
    read M t (zero M) ≠ read M t (two M) ∧ read M t (one M) ≠ read M t (two M) := by
  obtain ⟨i,j,k⟩ := first hn
  exact ⟨fun e => nz (N.ext (a.2 _ _ i j e)).symm,
    fun e => sn (1 : N M) (N.ext (a.2 _ _ i k e)).symm,
    fun e => ne_of_lt (next (1 : N M)) (N.ext (a.2 _ _ j k e))⟩

theorem tupleThree (a : InjTuple M (three M) A t) :
    t = IU631FO.ord3 M (read M t (zero M)) (read M t (one M)) (read M t (two M)) := by
  obtain ⟨i,j,k⟩ := first (refl (three M))
  apply M.ext
  intro p
  rw [canonG a.1,IU631FO.ord3,IU631FO.tripleMem]
  constructor
  · rintro ⟨l,hl,rfl⟩
    rcases threeCases hl with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (h|h|h)
    · exact ⟨_,i,h⟩
    · exact ⟨_,j,h⟩
    · exact ⟨_,k,h⟩

def put3 (M : Model.{u}) (a b c i : M.obj) :=
  if i = zero M then a else if i = one M then b else c
theorem putV {a b c i : Γ → M.obj} (ha : V C a) (hb : V C b) (hc : V C c) (hi : V C i) :
    V C (fun p => put3 M (a p) (b p) (c p) (i p)) :=
  V.ite (hi.eq (V.const _)) ha (V.ite (hi.eq (V.const _)) hb hc)

theorem p0 (a b c : M.obj) : put3 M a b c (zero M) = a := ite_eq_left rfl
theorem p1 (a b c : M.obj) : put3 M a b c (one M) = b :=
  (ite_eq_right (show one M ≠ zero M from fun h => nz (N.ext h))).trans (ite_eq_left rfl)
theorem p2 (a b c : M.obj) : put3 M a b c (two M) = c :=
  (ite_eq_right (show two M ≠ zero M from fun h => sn (1 : N M) (N.ext h))).trans
    (ite_eq_right (show two M ≠ one M from fun h => ne_of_lt (next (1 : N M)) (N.ext h.symm)))

theorem threeSize (h : triple M.mem A X) : Size (three M) A X := by
  obtain ⟨s,x,y,z,a,b,c,e⟩ := h
  obtain ⟨i,j,k⟩ := first (refl (three M))
  refine ⟨s,Equinumerous.of_definable (f:=put3 M x y z)
    (putV (V.const _) (V.const _) (V.const _) (V.root M)) ?_ ?_ ?_⟩
  · intro r hr
    rcases threeCases hr with rfl|rfl|rfl
    · rw [p0]; exact (e _).mpr (.inl rfl)
    · rw [p1]; exact (e _).mpr (.inr (.inl rfl))
    · rw [p2]; exact (e _).mpr (.inr (.inr rfl))
  · intro r t hr ht eq
    rcases threeCases hr with rfl|rfl|rfl <;> rcases threeCases ht with rfl|rfl|rfl <;>
      simp only [p0,p1,p2] at eq <;> first | rfl | contradiction | (have := eq.symm; contradiction)
  · intro r hr
    rcases (e r).mp hr with rfl|rfl|rfl
    · exact ⟨_,i,p0 _ _ _⟩
    · exact ⟨_,j,p1 _ _ _⟩
    · exact ⟨_,k,p2 _ _ _⟩

theorem sizeThree (h : Size (three M) A X) : triple M.mem A X := by
  obtain ⟨t,a,e⟩ := fromSize h
  obtain ⟨i,j,k⟩ := first (refl (three M))
  obtain ⟨l,m,r⟩ := distinct (refl _) a
  refine ⟨h.1,_,_,_,l,m,r,?_⟩
  intro y
  rw [e]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rcases threeCases hq with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (u|u|u)
    · exact ⟨_,i,u⟩
    · exact ⟨_,j,u⟩
    · exact ⟨_,k,u⟩

theorem ternaryU (a : hits M.mem A (fun x => M.mem x A)) : Unordered (three M) A := by
  obtain ⟨g,d,r⟩ := a
  have e (B : M.obj) : triple M.mem B = Size (three M) B :=
    funext fun _ => propext ⟨threeSize,sizeThree⟩
  rw [e] at d
  simp only [e] at r
  exact ⟨g,d,r⟩

end IU631Arbitrary
