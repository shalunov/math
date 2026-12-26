import IU844Size
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {A : Arithmetic M} {i j k : Num A} {U V W X Y Z P Q x : M}
set_option maxHeartbeats 27000000
set_option maxRecDepth 7800

theorem Size.bottom (h : Size X (0 : Num A)) : EmptySet X :=
  fun x hx => lt_irrefl _ (h.nonempty.mpr ⟨x,hx⟩)

theorem Size.remove (h : Size X (i+1)) :
    ∃ x Y, Size Y i ∧ ¬ x ∈ᵐ Y ∧ ∀ a, a ∈ᵐ X ↔ a ∈ᵐ Y ∨ a = x := by
  obtain ⟨x,hx⟩ := h.nonempty.mp (lt_of_le_of_lt (Num.nonneg i) (Num.succ_lt i))
  obtain ⟨U,u⟩ := A.zf.pairing x x
  have sing : ∀ a, a ∈ᵐ U ↔ a = x := fun a => (u a).trans (iff_of_eq (or_self _))
  obtain ⟨Y,d⟩ := A.zf.diff X U
  obtain ⟨k,sk,eq⟩ := h.diff (Size.singleton x sing)
    (fun a ha => ((sing a).1 ha).symm ▸ hx) d
  rw [add_comm 1] at eq
  obtain rfl := add_right_cancel eq
  refine ⟨x,Y,sk,fun h => ((d x).1 h).2 u.left,?_⟩
  intro a
  rw [d a,sing a]
  exact ⟨fun t => (Classical.em (a = x)).symm.imp_left (fun e => ⟨t,e⟩),
    fun t => t.elim And.left (fun e => e.symm ▸ hx)⟩

theorem Size.powStep (hy : Size Q j) (py : Power Y Q) (px : Power X P)
    (ne : ¬ x ∈ᵐ Y) (ins : ∀ a, a ∈ᵐ X ↔ a ∈ᵐ Y ∨ a = x) :
    Size P (j+j) := by
  let R := fun t u => ∀ a, a ∈ᵐ u ↔ a ∈ᵐ t ∨ a = x
  have dr : Internal₂ R := by
    intro α t u ht hu
    unfold R
    inside
  have tt : ∀ t, t ∈ᵐ Q → ∃! u, R t u := by
    intro t _
    obtain ⟨u,hu⟩ := A.zf.adjoin t x
    exact ⟨u,hu,fun v hv => A.zf.ext v u (fun a => (hv a).trans (hu a).symm)⟩
  obtain ⟨f,gf,rf⟩ := A.zf.graphOf R Q dr tt
  obtain ⟨B,hb⟩ := A.zf.collect R Q dr.diag tt
  have sb : Size B j := by
    refine hy.move ⟨f,⟨⟨gf,?_⟩,?_⟩,?_⟩
    · intro t u _ h
      exact (hb u).2 ⟨t,(rf t u).1 h⟩
    · intro u h
      obtain ⟨t,tq,r⟩ := (hb u).1 h
      exact ⟨t,tq,(rf t u).2 ⟨tq,r⟩⟩
    · intro t v u tu vu
      obtain ⟨tq,r⟩ := (rf t u).1 tu
      obtain ⟨vq,s⟩ := (rf v u).1 vu
      refine A.zf.ext t v ?_
      intro a
      by_cases e : a = x
      · subst a
        exact iff_of_false (fun h => ne ((py t).1 tq _ h)) (fun h => ne ((py v).1 vq _ h))
      · exact ⟨fun h => ((s a).1 ((r a).2 (.inl h))).resolve_right e,
          fun h => ((r a).1 ((s a).2 (.inl h))).resolve_right e⟩
  refine hy.union sb ?_ ?_
  · intro t tq tb
    obtain ⟨_,_,r⟩ := (hb t).1 tb
    exact ne ((py t).1 tq x ((r x).2 (.inr rfl)))
  · intro t
    rw [px t,py t,hb t]
    constructor
    · intro sub
      by_cases e : x ∈ᵐ t
      · right
        obtain ⟨v,hv⟩ := A.zf.sep (fun a => ¬ a = x) t (by inside)
        refine ⟨v,(py v).2 ?_,?_⟩
        · intro a av
          obtain ⟨at',ax⟩ := (hv a).1 av
          exact ((ins a).1 (sub a at')).resolve_right ax
        · intro a
          rw [hv a]
          exact ⟨fun t' => (Classical.em (a = x)).symm.imp_left (fun h => ⟨t',h⟩),
            fun t' => t'.elim And.left (fun h => h.symm ▸ e)⟩
      · exact .inl (fun a h => ((ins a).1 (sub a h)).resolve_right (fun q => e (q ▸ h)))
    · rintro (sub|⟨v,vq,h⟩)
      · exact fun a ha => (ins a).2 (.inl (sub a ha))
      · exact fun a ha => (ins a).2 (((h a).1 ha).imp_left ((py v).1 vq a))

theorem Size.powAux (i : Num A) :
    ∃ j : Num A, ∀ X P, Size X i → Power X P → Size P j := by
  let R := fun n => ∃ k, k ∈ᵐ A.w ∧ ∀ X P, Equip n X → Power X P → Equip k P
  refine Num.induction (fun i => ∃ j : Num A, ∀ X P, Size X i → Power X P → Size P j)
    R ?_ ?_ ?_ ?_ i
  · unfold R Power Sub
    repeat' first | apply FO.equip | in_step
  · intro n
    exact ⟨fun ⟨k,h⟩ => ⟨_,k.mem,h⟩,fun ⟨k,kw,h⟩ => ⟨⟨k,kw⟩,h⟩⟩
  · refine ⟨1,?_⟩
    intro X P sx px
    refine Size.singleton X ?_
    intro a
    rw [px a]
    exact ⟨fun sub => A.zf.extSub sub (fun x h => absurd h (sx.bottom x)),
      fun h => h.symm ▸ Sub.refl _⟩
  · rintro i ⟨j,ih⟩
    refine ⟨j+j,?_⟩
    intro X P sx px
    obtain ⟨x,Y,sy,ne,ins⟩ := sx.remove
    obtain ⟨Q,py⟩ := A.zf.power Y
    exact (ih Y Q sy py).powStep py px ne ins

noncomputable def pow2 (i : Num A) : Num A := (Size.powAux i).choose

theorem Size.power (h : Size X i) (p : Power X P) : Size P (pow2 i) :=
  (Size.powAux i).choose_spec X P h p

theorem pow2_exp (i : Num A) : NExpTwo i.val (pow2 i).val := by
  obtain ⟨P,hP⟩ := A.zf.power i.val
  exact ⟨P,hP,(Size.self i).power hP⟩

theorem pow2_next (i : Num A) : pow2 (i+1) = pow2 i + pow2 i := by
  obtain ⟨P,p⟩ := A.zf.power (i+1).val
  obtain ⟨Q,q⟩ := A.zf.power i.val
  exact ((Size.self _).power p).unique (((Size.self i).power q).powStep q p
    (A.zf.not_mem_self i.val) (Num.succ i))

theorem pow2_zero (A : Arithmetic M) : pow2 (0 : Num A) = 1 := by
  have p : Power A.zero A.one := by
    intro x
    exact ⟨fun h => (((A.so x).1 h).resolve_left (A.ez x)).symm ▸ Sub.refl _,
      fun h => (A.so x).2 (.inr (A.zf.emptyUnique (fun y hy => A.ez y (h y hy)) A.ez))⟩
  exact ((Size.self (0 : Num A)).power p).unique (Size.self (1 : Num A))

end IU844
