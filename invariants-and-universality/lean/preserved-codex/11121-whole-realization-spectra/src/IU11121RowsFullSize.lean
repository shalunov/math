import IU11121RowsFlipLaw
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem complement_zero_iff (pr : Probability V.toSets x b g) (ma : V.mem a b) :
    V.app g (omitE V x a) = V.empty ↔ V.app g a = V.app g x := by
  have al := sigma_field pr.1
  have ch := probability_charge pr
  have mt := inO al al.2.1 ma
  have eq := charge_part al ch al.2.1 ma (field_sub al ma)
  rw [← qty_zero ch.1 mt,← qty_val ch.1 ma,← qty_val ch.1 al.2.1,← eq]
  exact ⟨fun h => by rw [h,add_zero],
    fun h => add_left_cancel ((amount_eq h).symm.trans (add_zero _).symm)⟩

theorem meet_full (pr : Probability V.toSets x b g) (ma : V.mem a b) (mt : V.mem t b)
    (fa : V.app g a = V.app g x) (ft : V.app g t = V.app g x) :
    ∃ r, V.mem r a ∧ V.mem r t := by
  by_contra no
  have al := sigma_field pr.1
  apply probability_full pr
  rw [← fa]
  have sub : V.sub a (omitE V x t) := fun r m => (onO _ _ _ _).mpr
    ⟨field_sub al ma _ m,fun h => no ⟨r,m,h⟩⟩
  have le := IU11122.measure_mono pr ma (inO al al.2.1 mt) sub
  rw [(complement_zero_iff pr mt).mpr ft] at le
  exact empty_bound le

theorem square_full (P : Data V j x b c f g) (ma : V.mem a b) (fa : V.app g a = V.app g x)
    (sq : ProdSet V.toSets a a t) : V.AtMost (V.power j) t := by
  have sub := P.sub ma
  obtain ⟨R,hR⟩ := V.relate (V.power j) t (push j (V.env a))
    (fun z => ∃ r u, V.mem r (z 3) ∧ V.mem u (z 3) ∧ z 1 = V.ordered r u ∧
      ∀ i, V.mem i (z 2) → (V.mem i (z 0) ↔ ¬ ∃ v, V.atPair r i v ∧ V.atPair u i v))
      (by sets16410)
  apply disjoint_codes hR
  · intro s _
    obtain ⟨h,mh,flip⟩ := flip_all s P.alg.1
    obtain ⟨obs,ev⟩ := flip_law P mh flip
    obtain ⟨u,mu,pre⟩ := obs.2 a ma
    obtain ⟨r,mr,k⟩ := meet_full P.probability ma mu fa ((ev _ _ ma mu pre).symm.trans fa)
    have xh := (pre _).mp k
    have l := (P.alg.1 r).mp xh.1
    have n := (P.alg.1 _).mp (sub _ xh.2)
    refine ⟨_,(prod_mem sq).mpr ⟨mr,xh.2⟩,_,_,mr,xh.2,rfl,fun i mi => ?_⟩
    have eq : (∃ v, V.atPair r i v ∧ V.atPair (V.app h r) i v) ↔ ¬ V.mem i s := by
      refine Iff.trans ?_ (flip r xh.1 i mi)
      exact ⟨fun ⟨_,a,b⟩ => (map_at l a).trans (map_at n b).symm,
        fun e => ⟨_,(l.2 _ mi).2,e.symm ▸ (n.2 _ mi).2⟩⟩
    exact (not_not.symm.trans (not_congr eq.symm))
  · rintro u v _ mu mv _ ⟨r,w,_,_,rfl,h⟩ ⟨r',w',_,_,e,k⟩
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    apply V.laws.ext
    intro i
    by_cases mi : V.mem i j
    · exact (h _ mi).trans (k _ mi).symm
    exact iff_of_false (fun m => mi ((V.laws.power_spec _ _).mp mu i m))
      (fun m => mi ((V.laws.power_spec _ _).mp mv i m))

end
end IU11121.Spectra.FreshRows
