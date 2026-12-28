import FragReflect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

structure Candidate (W : Stock V) (H A T f : V.obj) (l : List Formula) : Prop where
  slice : Slice V H A T f l
  second : V.mem W.Q A
  packets : ∀ a b, V.mem a A → V.mem b A → Valid V a → V.sub b W.Q → Count V b →
    (Cross.Failure W a b ↔ Slice.FailureIn V T (V.app f V.omega) (V.app f (C V))
      (V.app f W.Q) (V.app f a) (V.app f b))

theorem candidate (W : Stock V) (l : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A T f, Universe V k χ H ∧ Candidate W H A T f l ∧
      V.sub S A ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨X,r⟩ := V.cartesian (C V) (C V)
  let L := X :: W.Q :: (C V) :: (pres V).carrier :: params
  let B := dataSet V S L
  obtain ⟨k,χ,H,h,b,_⟩ := universe_above V B
  have sub := h.transitive _ b
  have incl (x) (a : x ∈ L) : V.mem x B := (data_iff _).mpr (.inr (.inr a))
  have firstM := incl (pres V).carrier (by simp [L])
  have tapes := incl (C V) (by simp [L])
  have second := incl W.Q (by simp [L])
  have space := incl X (by simp [L])
  obtain ⟨g,m,d⟩ := ((tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h l)))).both
    ((agrees h inclusionFormula).both
      ((requirements h (sub _ firstM)).both (requests W H)))
  obtain ⟨A,t,i,z,y⟩ := closure m sub (data_count L c)
  obtain ⟨⟨u,v,e,a⟩,s,q,j⟩ := d _ i y
  have hull : Hull V H A l := ⟨i,z,t _ ((data_iff _).mpr (.inr (.inl rfl))),u,v,e,a⟩
  obtain ⟨Y,T,f,o⟩ := graph V A
  have eq := o.total
  subst Y
  have sl : Slice V H A T f l :=
    ⟨⟨hull,o⟩,h.transitive,s,q,t _ firstM,t _ tapes⟩
  refine ⟨_,_,_,_,_,_,h,⟨sl,t _ second,fun _ _ => sl.packet_transfer
    (W := W) h (t _ second) r (sub _ space) j⟩,?_,?_⟩
  · exact fun _ hx => t _ ((data_iff _).mpr (.inl hx))
  intro x hx
  exact t _ (incl x (by simp [L,hx]))

theorem candidate_master (W : Stock V) (l : List Formula) (params : List V.obj)
    (c : Count V S) (v : Valid V p) :
    ∃ k χ H A T f F g, Universe V k χ H ∧ Candidate W H A T f l ∧ V.sub S A ∧
      (∀ x ∈ params, V.mem x A) ∧ V.mem p A ∧ Walk V (V.app f (pres V).carrier) T p g ∧
      FirstMaster V T (V.app f (C V)) (V.app f (pres V).carrier) p F g (V.sUnion F) := by
  obtain ⟨_,_,_,_,_,_,h,d,s,m⟩ := candidate W l (p :: params) c
  have b := m p (List.mem_cons_self ..)
  obtain ⟨_,_,w,t⟩ := d.slice.master b v
  exact ⟨_,_,_,_,_,_,_,_,h,d,s,fun _ e => m _ (List.mem_cons_of_mem _ e),b,w,t⟩

end IU13B2.Dyadic.Fragment
