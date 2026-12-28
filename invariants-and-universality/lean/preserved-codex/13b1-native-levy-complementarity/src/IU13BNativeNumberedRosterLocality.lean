import IU13BNativeNumberedRosterWindow

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic.StemCode IU13B2.Dyadic.InternalTree.Loom.ClosedCertificate
open IU13B1.Large IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.NativeProjection
variable {M E : ZFCModel.{0}}

private theorem constrained_word_window_congr {π i q T m n u v u' v' b₀ l s k : M.obj}
    (lk : M.sub l k)
    (row : ∀ x y, M.mem x l → Address M π i y x → M.mem y k)
    (su : same M k u u') (sv : same M k v v') :
    ConstrainedWord M π i q T m n u v b₀ l s ↔
      ConstrainedWord M π i q T m n u' v' b₀ l s := by
  have guard (a b c : M.obj) (cl : M.sub c l) :
      ObservedGuard M π i m n u v b₀ c a b ↔ ObservedGuard M π i m n u' v' b₀ c a b := by
    constructor
    · intro h
      refine ⟨?_,?_,h.2.2⟩
      · intro j jc jm no
        exact (su _ (lk _ (cl _ jc))).symm.trans (h.1 _ jc jm no)
      · intro j x xc jn adr
        exact (sv _ (row _ _ (cl _ xc) adr)).symm.trans (h.2.1 _ _ xc jn adr)
    · intro h
      refine ⟨?_,?_,h.2.2⟩
      · intro j jc jm no
        exact (su _ (lk _ (cl _ jc))).trans (h.1 _ jc jm no)
      · intro j x xc jn adr
        exact (sv _ (row _ _ (cl _ xc) adr)).trans (h.2.1 _ _ xc jn adr)
  constructor
  · intro h j t a b jw jl tm ts p
    obtain ⟨x,y⟩ := h _ _ _ _ jw jl tm ts p
    exact ⟨x,(guard _ _ _ jl).mp y⟩
  · intro h j t a b jw jl tm ts p
    obtain ⟨x,y⟩ := h _ _ _ _ jw jl tm ts p
    exact ⟨x,(guard _ _ _ jl).mpr y⟩

/-- Agreement of the two visible tracks below the canonical finite
modulus fixes the literal numbered raw roster, not only projection. -/
theorem passing_numbered_roster_eq {F d π i q T m n u v u' v' b₀ Q Q' j k A A' : M.obj}
    (win : NumberedRosterWindow M F d π i j k)
    (p : PassingWords M F π i q T m n u v b₀ Q)
    (p' : PassingWords M F π i q T m n u' v' b₀ Q')
    (nc : NumberCut M Q d j A) (nc' : NumberCut M Q' d j A')
    (su : same M k u u') (sv : same M k v v') : A = A' := by
  apply M.laws.ext
  intro s
  rw [nc,nc']
  constructor
  · rintro ⟨w,c,cj,dc⟩
    obtain ⟨sf,l,lw,lm,t⟩ := (p _).mp w
    obtain ⟨lk,rr⟩ := win _ _ _ sf lw lm cj dc
    exact ⟨(p' _).mpr ⟨sf,l,lw,lm,(constrained_word_window_congr lk rr su sv).mp t⟩,c,cj,dc⟩
  · rintro ⟨w,c,cj,dc⟩
    obtain ⟨sf,l,lw,lm,t⟩ := (p' _).mp w
    obtain ⟨lk,rr⟩ := win _ _ _ sf lw lm cj dc
    exact ⟨(p _).mpr ⟨sf,l,lw,lm,(constrained_word_window_congr lk rr su sv).mpr t⟩,c,cj,dc⟩

private theorem roster_window_sub_check (e : Inclusion M E) {a b : M.obj} :
    E.sub (e.j a) (e.j b) ↔ M.sub a b :=
  ⟨fun q i hi => (e.mem i b).mp (q _ ((e.mem i a).mpr hi)),sub_image e⟩

private theorem roster_window_addr_check (e : Inclusion M E) {π i x y : M.obj} :
    Address E (e.j π) (e.j i) (e.j y) (e.j x) ↔ Address M π i y x := by
  rw [address_iff,address_iff,←e.ordered,e.graph]

theorem numbered_roster_window_check (e : Inclusion M E) {F d π i j k : M.obj}
    (grid : Grid M π) :
    NumberedRosterWindow E (e.j F) (e.j d) (e.j π) (e.j i) (e.j j) (e.j k) ↔
      NumberedRosterWindow M F d π i j k := by
  constructor
  · intro h s n c sf nw sm cj dc
    have b := h (e.j s) (e.j n) (e.j c) ((e.mem _ _).mpr sf)
      (e.natural ▸ (e.mem _ _).mpr nw) (e.natural ▸ map_image e sm)
      ((e.mem _ _).mpr cj) ((e.graph _ _ _).mpr dc)
    exact ⟨(roster_window_sub_check e).mp b.1,fun x y xn adr =>
      (e.mem y k).mp (b.2 _ _ ((e.mem _ _).mpr xn) ((roster_window_addr_check e).mpr adr))⟩
  · intro h s n c sf nw sm cj dc
    obtain ⟨s,sf₀,rfl⟩ := (e.members _ _).mp sf
    obtain ⟨n,nw₀,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ nw)
    obtain ⟨c,cj₀,rfl⟩ := (e.members _ _).mp cj
    have b := h s n c sf₀ nw₀ (inclusion_map_back e (e.natural.symm ▸ sm)) cj₀ ((e.graph _ _ _).mp dc)
    refine ⟨(roster_window_sub_check e).mpr b.1,?_⟩
    intro x y xn adr
    obtain ⟨x,xn₀,rfl⟩ := (e.members _ _).mp xn
    obtain ⟨P,prod,pm,_⟩ := grid_up grid e
    obtain ⟨u,v,_,vn,z⟩ := (prod _).mp (pair_domain pm (address_iff.mp adr)).1
    have yw := (ordered_inj (M := E) z).2.symm ▸ vn
    obtain ⟨y,_,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ yw)
    exact (e.mem _ _).mpr (b.2 x y xn₀ ((roster_window_addr_check e).mp adr))

/-- The same original modulus graph supplies the least internal cut
in the receiving model, including every model-natural cut index. -/
theorem actual_numbered_roster_window_map_check (e : Inclusion M E) {F d π i H : M.obj}
    (grid : Grid M π) (hm : M.Map H M.omega M.omega)
    (ground : ∀ j, M.mem j M.omega → NumberedRosterWindow M F d π i j (M.app H j) ∧
      ∀ k, M.mem k (M.app H j) → ¬NumberedRosterWindow M F d π i j k) :
    E.Map (e.j H) E.omega E.omega ∧
      ∀ j, E.mem j E.omega →
        NumberedRosterWindow E (e.j F) (e.j d) (e.j π) (e.j i) j (E.app (e.j H) j) ∧
        ∀ k, E.mem k (E.app (e.j H) j) →
          ¬NumberedRosterWindow E (e.j F) (e.j d) (e.j π) (e.j i) j k := by
  refine ⟨omega_map_image e hm,?_⟩
  intro j jw
  obtain ⟨j,jn,rfl⟩ := (e.members M.omega _).mp (e.natural.symm ▸ jw)
  rw [app_image e hm jn]
  refine ⟨(numbered_roster_window_check e grid).mpr (ground _ jn).1,?_⟩
  intro k kk h
  obtain ⟨k,kk₀,rfl⟩ := (e.members _ _).mp kk
  exact (ground _ jn).2 _ kk₀ ((numbered_roster_window_check e grid).mp h)

end IU13B1.NativeProjection

