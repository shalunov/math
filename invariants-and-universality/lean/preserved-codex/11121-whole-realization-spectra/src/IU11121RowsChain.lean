import IU11121RowsContinuum
import IU11122CoverUnions
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


theorem chain_read (pr : Probability V.toSets x b μ) (mp : V.Map p V.omega b)
    (chain : ∀ i j, V.mem i V.omega → V.mem j V.omega →
      V.sub (V.app p i) (V.app p j) ∨ V.sub (V.app p j) (V.app p i))
    (un : UnionSeq V.toSets p a) (hit : V.mem q (V.app μ a)) :
    ∃ n, V.mem n V.omega ∧ V.mem q (V.app μ (V.app p n)) := by
  obtain ⟨f,pref,_⟩ := IU11122.measurable_prefixes pr.1 mp
  obtain ⟨n,mn,read⟩ := (pr.2.2.2.2.2.2 f a pref.1 pref.increasing (pref.union mp un) q).mp hit
  have ind := V.induct (push f (V.env p))
    (fun z => ∃ i d e, V.atPair (z 1) (z 0) d ∧ V.atPair (z 2) i e ∧ V.sub d e) (by sets16410)
  have cover (k) (mk : V.mem k V.omega) :
      ∃ i d e, V.atPair f k d ∧ V.atPair p i e ∧ V.sub d e := by
    apply ind
    · refine ⟨_,_,_,(pref.1.2 _ V.laws.infinity.1.1).2,(mp.2 _ mn).2,?_⟩
      rw [pref.2.1]
      exact fun _ h => (V.laws.empty_spec _ h).elim
    rintro t mt ⟨i,d,e,td,ie,sub⟩
    change V.atPair f t d at td
    change V.atPair p i e at ie
    have mi := (pair_domain mp ie).1
    rw [← map_at pref.1 td,← map_at mp ie] at sub
    have nxt := (pref.1.2 _ (V.laws.infinity.1.2 _ mt)).2
    rcases chain _ _ mt mi with h|h
    · exact ⟨_,_,_,nxt,(mp.2 _ mi).2,fun z hz =>
        ((pref.2.2 t mt z).mp hz).elim (sub z) (h z)⟩
    exact ⟨_,_,_,nxt,(mp.2 _ mt).2,fun z hz =>
      ((pref.2.2 t mt z).mp hz).elim (fun m => h z (sub z m)) id⟩
    all_goals exact mk
  obtain ⟨i,d,e,td,ie,sub⟩ := cover n mn
  have mi := (pair_domain mp ie).1
  rw [← map_at pref.1 td,← map_at mp ie] at sub
  exact ⟨_,mi,IU11122.measure_mono pr (pref.1.2 _ mn).1 (mp.2 _ mi).1 sub _ read⟩

theorem same_unit (h : UnitOne V.toSets x) (k : UnitOne V.toSets y) : x = y :=
  V.laws.ext _ _ fun q => (h q).trans (k q).symm

theorem sum_reversal (ca : Cut V.toSets a) (cd : Cut V.toSets d)
    (cx : Cut V.toSets x) (cy : Cut V.toSets y) (cz : Cut V.toSets z)
    (ad : Add V.toSets a d z) (xy : Add V.toSets x y z) (ax : V.sub a x) :
    V.sub y d := by
  apply reflect_sub cy cd (2+1)
  intro m hm
  have h := (sum_grid cx cy cz xy hm).1
  have k := (sum_grid ca cd cz ad hm).2
  have l := idx_mono ca cx hm ax
  apply le_of_not_gt
  intro bad
  have bound : idx V x m + idx V y m ≤ idx V x m + (idx V d m + (2+1)) := calc
    _ ≤ idx V z m + 1 := h
    _ ≤ idx V a m + idx V d m + 2 + 1 := add_le_add_left k _
    _ ≤ idx V x m + idx V d m + 2 + 1 := add_le_add_left (add_le_add_left (add_le_add_left l _) _) _
    _ = _ := by rw [add_assoc (idx V x m + idx V d m),add_assoc]
  exact (plus_strict bad _).not_ge bound

end
end IU11121.Spectra.FreshRows
