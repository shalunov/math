import NativeFaceWidth1634

/-! Encode a triple together with a countable lookup table by one
ordinal. An internal total function reads back every valid packet. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
open IU1634.Syntax.LMSW
noncomputable section
namespace Face
variable {V : ZFCModel.{0}} {K k m F H A B T U x y z w a b c d : V.obj}


theorem totalize {R : V.obj → V.obj → Prop} (r : Bin V R) (A B : V.obj) {y₀ : V.obj} (b : V.mem y₀ B) :
    ∃ f, V.Map f A B ∧ ∀ x, V.mem x A →
      (∃ y, V.mem y B ∧ R x y) → R x (V.app f x) := by
  obtain ⟨T,t⟩ := V.defineRel A B _ r
  obtain ⟨U,u⟩ := V.defineRel A B (fun x y => V.atPair T x y ∨
      ¬∃ z, V.mem z B ∧ V.atPair T x z) (by slots1634)
  obtain ⟨f,m,l⟩ := select u (by
    intro x _
    by_cases h : ∃ y, V.mem y B ∧ V.atPair T x y
    · obtain ⟨y,hy,g⟩ := h
      exact ⟨_,hy,.inl g⟩
    exact ⟨_,b,.inr h⟩)
  refine ⟨_,m,?_⟩
  rintro x hx ⟨y,hy,p⟩
  exact (t.2 _ _ hx (m.2 _ hx).1).mp ((l _ hx).resolve_right fun h =>
    h ⟨_,hy,(t.2 _ _ hx hy).mpr p⟩)

structure Pack (V : ZFCModel.{0}) (K : V.obj) where
  B : V.obj
  T : V.obj
  U : V.obj
  S : V.obj
  Y : V.obj
  F : V.obj
  read : V.obj
  pair : V.Product K K B
  triple : V.Product K B T
  four : V.Product K T U
  tables : ∀ s, V.mem s S ↔ V.sub s B ∧ V.AtMost s V.omega
  pairs : V.Product T S Y
  labels : V.Map F Y K
  recover : ∀ p, V.mem p Y → V.ev read (V.app F p) = p

theorem pack (i : V.InfiniteCard K) (cp : V.CountablePower K) : Nonempty (Pack V K) := by
  obtain ⟨B,b⟩ := V.cartesian K K
  obtain ⟨T,t⟩ := V.cartesian K B
  obtain ⟨U,u⟩ := V.cartesian K T
  obtain ⟨S,s⟩ := V.defineSet (V.power B) (fun x => V.AtMost x V.omega)
    (DP.bound (DF.input _) (DF.const _ _))
  have mem (x) : V.mem x S ↔ V.sub x B ∧ V.AtMost x V.omega := by rw [s,V.laws.power_spec]
  have pair := square i b
  have width := countable_family i cp pair (fun _ => (mem _).mp)
  obtain ⟨Y,y⟩ := V.cartesian T S
  obtain ⟨F,m,j⟩ := product_low y i (product_low t i (V.refl_bound _) pair) width
  have zero := inf_sub i _ V.laws.infinity.1.1
  have empty : V.mem V.empty S := (mem _).mpr
    ⟨fun _ h => (V.laws.empty_spec _ h).elim,finite_low V.finite_empty ⟨V.omega_card,.inl rfl⟩⟩
  have t₀ := (t _).mpr ⟨_,_,zero,(b _).mpr ⟨_,_,zero,zero,rfl⟩,rfl⟩
  have y₀ := (y _).mpr ⟨_,_,t₀,empty,rfl⟩
  obtain ⟨g,h,l⟩ := totalize (R:=fun x z => V.atPair F z x) (by slots1634) K Y y₀
  refine ⟨⟨B,T,U,S,Y,F,g,b,t,u,mem,y,m,?_⟩⟩
  intro p hp
  have z := (m.2 _ hp).1
  rw [ev_map h z]
  exact j _ _ (h.2 _ z).1 hp (map_at m (l _ z ⟨_,hp,(m.2 _ hp).2⟩))

theorem Pack.tri_mem (g : Pack V K) (ha : V.mem a K) (hb : V.mem b K) (hc : V.mem c K) :
    V.mem (tri V.toSets a b c) g.T :=
  (g.triple _).mpr ⟨_,_,ha,(g.pair _).mpr ⟨_,_,hb,hc,rfl⟩,rfl⟩

theorem Pack.quad_mem (g : Pack V K) (ha : V.mem a K) (hb : V.mem b K) (hc : V.mem c K)
    (hd : V.mem d K) : V.mem (quad V.toSets a b c d) g.U :=
  (g.four _).mpr ⟨_,_,ha,g.tri_mem hb hc hd,rfl⟩

end Face
end
end IU1634.Native
