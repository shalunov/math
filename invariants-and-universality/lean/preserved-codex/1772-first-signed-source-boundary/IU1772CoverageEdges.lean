import IU1772CoverageSigns
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 4800000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! At a fixed earlier condition, actual negative host edges remain
negative on its whole cone. Compare them to the chosen guest signs. -/

variable (W : Space M) (P : InternalForcing M) (hn : n ∈ M) (ht : t ∈ M)
    (hy : Pow M (prod t t) Y)
local notation "Q₀" => firstOrder W hn ht hy
local notation "A₀" => together W P Q₀
local notation "C₀" => InternalForcing.carrier A₀
local notation "O₀" => InternalForcing.orderCode A₀
local notation "F₀" => request M t C₀ K
local notation "H₀" => host M t C₀

theorem host_negative (hp : pair p (pair a f) ∈ C₀) (hz : z ∈ a) (hw : w ∈ a)
    (e : pair z w ∉ f) : Neg C₀ O₀ H₀ (pair z w) (pair p (pair a f)) := by
  rintro u hu l ⟨v,hv,k,m⟩
  obtain ⟨q,hq,b,g,hg,rfl⟩ := decompose W P hn ht hy hu
  obtain ⟨r,hr,c,h,hc,rfl⟩ := decompose W P hn ht hy hv
  have t₁ := restrict_graph W P hn ht hy hu hp l
  have t₂ := restrict_graph W P hn ht hy hu hv k
  obtain ⟨_,cm,_,hm,gh⟩ := (first_iff hy).mp hc
  have bit := (host_bit W (rel_pair.mp m).1 hv (W.down P.carrier_mem hr) cm hm).mp m
  obtain ⟨zc,wc⟩ := pair_mem_prod.mp (gh.1 bit)
  exact e ((t₁.2 _ hz _ hw).mp ((t₂.2 _ zc _ wc).mpr bit))

theorem fixed_sign (hp : pair p (pair a f) ∈ C₀) (hz : z ∈ a) (hw : w ∈ a)
    (dec : Decided C₀ O₀ F b (pair p (pair a f)))
    (sign : pair z w ∈ f ↔ Hit C₀ O₀ F b (pair p (pair a f))) :
    Agree C₀ O₀ F b H₀ (pair z w) (pair p (pair a f)) := by
  let s : (A₀).Conditions := ⟨_,hp⟩
  by_cases h : pair z w ∈ f
  · obtain ⟨q,k⟩ := pair_mem_prod.mp hp
    obtain ⟨sub,m,_,l,_⟩ := (first_iff hy).mp k
    have e := (host_bit W (pair_mem_prod.mpr ⟨sub hz,sub hw⟩) hp
      (W.down P.carrier_mem q) m l).mpr h
    exact yes_agree (P := A₀) (p := s) (hit_yes (P := A₀) (s := s) (sign.mp h)) (pos_yes e)
  exact neg_agree (P := A₀) (p := s) (dec.resolve_left (fun k => h (sign.mpr k)))
    (host_negative W P hn ht hy hp hz hw h)

theorem compare_both (hp : pair p (pair a f) ∈ C₀)
    (hx : x ∈ t) (hv : y ∈ t) (hz : z ∈ a) (hw : w ∈ a) (eq : x = y ↔ z = w)
    (dec : Decided C₀ O₀ F₀ (pair x y) (pair p (pair a f)))
    (sign : pair z w ∈ f ↔ Hit C₀ O₀ F₀ (pair x y) (pair p (pair a f))) :
    Two M C₀ O₀ F₀ H₀ t (pair p (pair a f)) (image x z) (image y w) ∧
    Two M C₀ O₀ F₀ H₀ t (pair p (pair a f)) (image y w) (image x z) := by
  obtain ⟨sub,_,_,_,graph⟩ := (first_iff hy).mp (pair_mem_prod.mp hp).2
  have sym {q} := hit_sym (K := K) (p := q) (C := C₀) (O := O₀) W ht hx hv
  have flip : Decided C₀ O₀ F₀ (pair y x) (pair p (pair a f)) := by
    rcases dec with pos|neg
    · exact .inl (sym.mp pos)
    exact .inr (fun u hu l h => neg _ hu l (sym.mpr h))
  have bit : pair w z ∈ f ↔ pair z w ∈ f :=
    ⟨graph.2.2 _ hw _ hz,graph.2.2 _ hz _ hw⟩
  refine ⟨(two_images W ht hx hv (sub hz) (sub hw)).mpr
    ⟨eq,fixed_sign W P hn ht hy hp hz hw dec sign⟩,
    (two_images W ht hv hx (sub hw) (sub hz)).mpr ⟨?_,?_⟩⟩
  · exact eq_comm.trans (eq.trans eq_comm)
  exact fixed_sign W P hn ht hy hp hw hz flip (bit.trans (sign.trans sym))

theorem compare_self (hp : pair p (pair a f) ∈ C₀) (hx : x ∈ t) (hz : z ∈ a) :
    Two M C₀ O₀ F₀ H₀ t (pair p (pair a f)) (image x z) (image x z) := by
  have k := (guest_bit (K := zeroMatrix t C₀ K) W ht hx hx hp).mpr (.inl rfl)
  have l : Hit C₀ O₀ F₀ (pair x x) (pair p (pair a f)) :=
    ⟨_,hp,(A₀).refl ⟨_,hp⟩,k⟩
  have m := ((first_iff hy).mp (pair_mem_prod.mp hp).2).2.2.2.2.2.1 z hz
  exact (compare_both W P hn ht hy hp hx hx hz hz (iff_of_true rfl rfl) (.inl l) (iff_of_true m l)).1

end MixedBV.Ground.Relative.Native.Signed
end
