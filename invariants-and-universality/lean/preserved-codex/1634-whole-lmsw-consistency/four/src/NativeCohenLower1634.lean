import NativeFresh1634

/-! The generated sequence of pairwise different reals as an actual
injection in the product quotient. Both orders of the grid are allowed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing

noncomputable section
variable {V : ZFCModel.{0}} {P : Poset V} {G H : Set V.obj} {A X o : V.obj}

theorem grid_lower (e : Coded V P) (g : Generic P G) (h : o ∈ G) (z : (carrier e g o).ZFC)
    (d : V.Product A V.omega X) (k : Generic (add V X V.omega) H)
    (B : g.Domain) (b : ∀ t, g.mem t B ↔ ∃ q ∈ H, inc g o q = t) :
    (carrier e g o).AtMost (inc g o A) ((carrier e g o).power (carrier e g o).omega) := by
  let E := model e g o z
  let bit (x n : E.obj) := ∃ p, E.mem p B ∧ E.atPair p (E.ordered x n) (inc g o V.one)
  obtain ⟨W,w⟩ := E.defineRel (inc g o A) (E.power E.omega)
    (fun x S => ∀ n, E.mem n S ↔ E.mem n E.omega ∧ bit x n) (by unfold bit; slots1634)
  have read (x n) : bit (inc g o x) (inc g o n) ↔ rowBit V H x n := by
    unfold bit
    rw [←inc_ordered e g h]
    constructor
    · rintro ⟨t,ht,l⟩
      obtain ⟨q,hq,rfl⟩ := (b _).mp ht
      exact ⟨q,hq,(inc_entry e g h _ _ _).mp l⟩
    · rintro ⟨q,hq,l⟩
      exact ⟨_,(b _).mpr ⟨q,hq,rfl⟩,(inc_entry e g h _ _ _).mpr l⟩
  apply disjoint_codes w
  · intro i _
    obtain ⟨S,s⟩ := E.defineSet E.omega (bit i) (by unfold bit; slots1634)
    exact ⟨S,(E.laws.power_spec _ _).mpr (fun _ t => ((s _).mp t).1),s⟩
  intro i j T hi hj _ r s
  obtain ⟨x,hx,rfl⟩ := (inc_members g h _ _).mp hi
  obtain ⟨y,hy,rfl⟩ := (inc_members g h _ _).mp hj
  by_contra ne
  obtain ⟨n,hn,u,l⟩ := row_diff d k hx hy (fun v => ne (congrArg _ v))
  have p := (r (inc g o n)).mpr ⟨(inc_mem e g h _ _).mpr hn,(read _ _).mpr u⟩
  exact l ((read _ _).mp ((s _).mp p).2)

theorem right_lower (d : V.Product A V.omega X) (s : Synced P (add V X V.omega))
    (e : Coded V (pairOrder V P (add V X V.omega))) (h : o ∈ s.J)
    (z : (carrier e s.full o).ZFC) :
    (carrier e s.full o).AtMost (inc s.full o A)
      ((carrier e s.full o).power (carrier e s.full o).omega) := by
  let E := model e s.full o z
  obtain ⟨p,hp⟩ := s.left.nonempty
  obtain ⟨Y,_,l,_⟩ := add_coded V X V.omega
  obtain ⟨F,_,f,_⟩ := (world e s.full h).interpretation
  obtain ⟨B,b⟩ := E.defineSet (inc s.full o Y)
    (fun q => E.mem (E.ordered (inc s.full o p) q) (s.full.name F)) (by slots1634)
  apply grid_lower e s.full h z d s.right B
  intro t
  constructor
  · intro u
    obtain ⟨x,m⟩ := (b _).mp u
    obtain ⟨q,_,rfl⟩ := (inc_members s.full h _ _).mp x
    rw [←inc_ordered e s.full h] at m
    exact ⟨_,((s.factor _ _).mp ((f _).mp m)).2,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine (b (inc s.full o q)).mpr ⟨(inc_mem e s.full h _ _).mpr ((l _).mpr (s.right.valid _ hq)),?_⟩
    rw [←inc_ordered e s.full h]
    exact (f _).mpr ((s.factor _ _).mpr ⟨hp,hq⟩)

theorem left_lower (d : V.Product A V.omega X) (s : Synced (add V X V.omega) P)
    (e : Coded V (pairOrder V (add V X V.omega) P)) (h : o ∈ s.J)
    (z : (carrier e s.full o).ZFC) :
    (carrier e s.full o).AtMost (inc s.full o A)
      ((carrier e s.full o).power (carrier e s.full o).omega) := by
  let E := model e s.full o z
  obtain ⟨p,hp⟩ := s.right.nonempty
  obtain ⟨Y,_,l,_⟩ := add_coded V X V.omega
  obtain ⟨F,_,f,_⟩ := (world e s.full h).interpretation
  obtain ⟨B,b⟩ := E.defineSet (inc s.full o Y)
    (fun q => E.mem (E.ordered q (inc s.full o p)) (s.full.name F)) (by slots1634)
  apply grid_lower e s.full h z d s.left B
  intro t
  constructor
  · intro u
    obtain ⟨x,m⟩ := (b _).mp u
    obtain ⟨q,_,rfl⟩ := (inc_members s.full h _ _).mp x
    rw [←inc_ordered e s.full h] at m
    exact ⟨_,((s.factor _ _).mp ((f _).mp m)).1,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    refine (b (inc s.full o q)).mpr ⟨(inc_mem e s.full h _ _).mpr ((l _).mpr (s.left.valid _ hq)),?_⟩
    rw [←inc_ordered e s.full h]
    exact (f _).mpr ((s.factor _ _).mpr ⟨hq,hp⟩)
end
end IU1634.Native
