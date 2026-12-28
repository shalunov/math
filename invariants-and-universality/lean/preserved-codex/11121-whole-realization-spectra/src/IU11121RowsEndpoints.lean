import IU11121RowsRayCover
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


def MixedBits (V : ZFCModel.{0}) (o f z : V.obj) :=
  (∃ q, V.mem q o ∧ ¬ V.mem z (V.app f q)) ∧ (∃ q, V.mem q o ∧ V.mem z (V.app f q))

theorem both_bits (law : Law V i b μ p d ρ) (pr : Probability V.toSets p d ν)
    (be : BaseField V b i e) (se : Sigma V.toSets p e) (ed : V.sub e d)
    (base : SameBase V e ρ ν) (ro : RayRoster V i (V.app μ i) p d e ρ ν f g) :
    ∃ s, V.mem s d ∧ V.app ρ s = V.empty ∧ ∀ z, V.mem z p → ¬ V.mem z s →
      MixedBits V (V.app μ i) f z := by
  have ho := law.1.2.1.2.2.2.2.1
  have rad := interval_full law.1.1 law.1.2.1
  have R₀ := law.2.2.1
  have al := sigma_field pr.1
  have eq : StripMatch V e ρ V.empty ν V.empty := by
    intro u _
    have emp : meetE V u V.empty = V.empty := V.laws.ext _ _ fun x =>
      (onM _ _ _ _).trans (and_iff_right_of_imp fun h => (V.laws.empty_spec _ h).elim)
    rw [emp,charge_zero al (probability_charge R₀),charge_zero al (probability_charge pr)]
  obtain ⟨s,ms,zs,yes⟩ := tails_transfer law pr be se ed base ho ro
    (fun _ m => m) (inE al) (inE al)
    (fun _ _ _ _ _ _ _ m => (V.laws.empty_spec _ m).elim) eq (by
      intro z mz
      obtain ⟨x,y,_,my,rfl⟩ := (law.2.1.1 _).mp mz
      obtain ⟨_,ne,sub,_⟩ := (rad _).mp my
      obtain ⟨q,mq⟩ := inhabited_of_ne (V:=V) ne
      exact iff_of_true (V.laws.empty_spec _) ⟨_,sub _ mq,
        fun k => ((ray_member ro law.2.1.1 (sub _ mq) x y).mp k).2.2 mq⟩)
  have full : SmallUnion V (V.app μ i) g p := by
    intro z
    constructor
    · intro mz
      obtain ⟨x,y,mx,my,rfl⟩ := (law.2.1.1 _).mp mz
      obtain ⟨_,_,sub,ne⟩ := (rad _).mp my
      by_contra no
      exact ne (sub_eq (V:=V) sub fun q mq => Classical.byContradiction fun n =>
        no ⟨_,mq,(ray_member ro law.2.1.1 mq x y).mpr ⟨mx,my,n⟩⟩)
    rintro ⟨q,mq,h⟩
    exact event_subset pr.1 (ro.2.1.2 _ mq).1 _ h
  have cov (q) (mq : V.mem q (V.app μ i)) : V.app ρ (omitE V (V.app f q) p) = V.empty := by
    rw [show omitE V (V.app f q) p = V.empty from V.laws.ext _ _ fun z =>
      (onO _ _ _ _).trans (iff_of_false (fun k => k.2
        (event_subset pr.1 (ro.1.2 _ mq).1 _ k.1)) (V.laws.empty_spec _))]
    exact R₀.2.2.2.1
  obtain ⟨t,mt,zt,no⟩ := chain_transfer R₀ pr (unit_countable ho) ro.1 ro.2.1
    al.2.1 al.2.1 (same_unit R₀.2.2.2.2.1 pr.2.2.2.2.1)
    (fun _ m => match_total R₀ pr se (ro.1.2 _ m).1 (ro.2.1.2 _ m).1 (ro.2.2 _ m).2.1)
    cov (fun _ _ m n => ray_nested law.1.1 law.2.1.1 ro m n) full
  refine ⟨_,inJ al ms mt,IU11122.null_patch_step R₀ ms mt (inJ al ms mt) (onJ _ _ _) zs zt,?_⟩
  intro z mz n
  rw [onJ] at n
  exact ⟨(yes _ mz (fun m => n (.inl m))).mp (V.laws.empty_spec _),
    (no _ (fun m => n (.inr m))).mp mz⟩

def RoundBits (V : ZFCModel.{0}) (o f z q : V.obj) :=
  (¬ ∃ t, V.atPair f q t ∧ V.mem z t) ↔
    ∃ r, V.mem r o ∧ RatLT V.toSets q r ∧ ¬ ∃ t, V.atPair f r t ∧ V.mem z t

theorem round_read (mf : V.Map f o d) (mq : V.mem q o) :
    RoundBits V o f z q ↔ (¬ V.mem z (V.app f q) ↔
      ∃ r, V.mem r o ∧ RatLT V.toSets q r ∧ ¬ V.mem z (V.app f r)) := by
  have h (r) (mr : V.mem r o) : (∃ t, V.atPair f r t ∧ V.mem z t) ↔ V.mem z (V.app f r) :=
    ⟨fun ⟨_,k,m⟩ => by rw [map_at mf k];exact m,fun m => ⟨_,(mf.2 _ mr).2,m⟩⟩
  unfold RoundBits
  rw [h q mq]
  exact iff_congr Iff.rfl (exists_congr fun r => and_congr_right fun mr => by rw [h _ mr])

end
end IU11121.Spectra.FreshRows
