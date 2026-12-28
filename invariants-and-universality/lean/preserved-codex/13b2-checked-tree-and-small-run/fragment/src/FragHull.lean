import FragFull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open IU11121.Hull

structure Hull (V : ZFCModel.{0}) (H A : V.obj) (l : List Formula) : Prop where
  inside : V.sub A H
  count : Count V A
  nat : V.mem V.omega A
  pairs : Tuples V A
  elements : Full V A
  ext : Ext V A
  agreement : Elementary V H l A

variable {l : List Formula}

theorem Hull.digits (h : Hull V H A l) : V.sub V.omega A :=
  h.elements _ h.nat (sub_bound (fun _ m => m))

theorem Hull.roster (h : Hull V H A l) : ∃ f, V.Map f V.omega A ∧ V.Onto f V.omega A :=
  onto_of_small h.count ⟨_,h.nat⟩

theorem take_hull (h : Universe V k χ H) (l : List Formula) (s : V.sub S H) (d : Count V S)
    (m : V.mem V.omega S) : ∃ A, Hull V H A l ∧ V.sub S A := by
  obtain ⟨f,r,w⟩ := (tuples h).both ((full V H h.transitive).both
    ((extensional h).both (elementary h l)))
  obtain ⟨A,a,b,c,e⟩ := closure r s d
  obtain ⟨p,q,u,v⟩ := w _ b e
  exact ⟨A,⟨b,c,a _ m,p,q,u,v⟩,a⟩

/-- All internally countably many coordinates and finitely many parameters can be
retained at once. Neither enumeration uses an external standardness hypothesis. -/
theorem generated (l : List Formula) (params : List V.obj) (c : Count V S) :
    ∃ k χ H A, Universe V k χ H ∧ Hull V H A l ∧ V.sub S A ∧
      (∀ x ∈ params, V.mem x A) ∧ (∃ f, V.Map f V.omega A ∧ V.Onto f V.omega A) := by
  obtain ⟨k,χ,H,h,m,_⟩ := universe_above V (dataSet V S params)
  obtain ⟨A,b,s⟩ := take_hull h l (h.transitive _ m) (data_count params c)
    ((data_iff _).mpr (.inr (.inl rfl)))
  exact ⟨_,_,_,_,h,b,fun _ e => s _ ((data_iff _).mpr (.inl e)),
    fun _ e => s _ ((data_iff _).mpr (.inr (.inr e))),b.roster⟩

end IU13B2.Dyadic.Fragment
