import IU11122LengthPrefixCheck

set_option maxHeartbeats 16000000
set_option maxRecDepth 5200
open IU16410 IU16410.ZFCModel IU16410.CohenRealization
open IU11121.Forcing IU11121.Extension IU11121.ProductSpace
namespace IU11122
open IU11121
noncomputable section
variable {V : ZFCModel.{0}} {i j k x y b c u v w a d e f g p q r t s n l h o z μ ν η : V.obj}
variable {S X Y Z U H Q T R P J W I : V.obj}
variable {A B C D E F G K L M N₀ : N V}
variable {A₀ A₁ B₀ B₁ C₀ C₁ D₀ D₁ I₀ J₀ H₀ K₀ : N V}

theorem padded_comparison (cat : OpenCatalog V J) (len : LengthGraph V J h)
    (mp : V.Map p V.omega J) (mr : V.Map r V.omega J)
    (a : Totals V h p s) (b : Totals V h r t) (mk : V.mem k V.omega)
    (pad : ∀ i, V.mem i k → V.app p i ≠ openPad V → V.app p i = V.app r i) :
    V.sub (V.app s k) (V.app t k) := by
  obtain ⟨_,ms⟩ := a.1
  obtain ⟨_,mt⟩ := b.1
  let pred := fun n => V.sub n k → ∃ u v, V.atPair s n u ∧ V.atPair t n v ∧ V.sub u v
  have read (i) (mi : V.mem i V.omega) :
      pred i ↔ (V.sub i k → V.sub (V.app s i) (V.app t i)) := by
    constructor
    · intro w l
      obtain ⟨u,v,e,f,q⟩ := w l
      rw [map_at ms e,map_at mt f]
      exact q
    exact fun w l => ⟨_,_,(ms.2 _ mi).2,(mt.2 _ mi).2,w l⟩
  have ind := V.induct (push k (push s (V.env t))) (fun z => V.sub (z 0) (z 1) →
    ∃ u v, V.atPair (z 2) (z 0) u ∧ V.atPair (z 3) (z 0) v ∧ V.sub u v) (by int16410)
  have alln : ∀ n, V.mem n V.omega → pred n := by
    apply ind
    · apply (read _ V.laws.infinity.1.1).mpr
      rw [a.2.1,b.2.1]
      exact fun _ _ m => m
    intro n mn ih
    have sn := V.laws.infinity.1.2 _ mn
    apply (read _ sn).mpr
    intro l
    have le := (read _ mn).mp ih (fun i mi => l i ((V.mem_succ _ _).mpr (.inl mi)))
    have nk := l n ((V.mem_succ _ _).mpr (.inr rfl))
    have ch (i) (mi : V.mem i J) := open_length_cut (len.2 _ mi)
    refine add_mono (a.2.2 _ mn).1 (ch _ (mp.2 _ mn).1) (a.2.2 _ sn).1
      (b.2.2 _ mn).1 (ch _ (mr.2 _ mn).1) (b.2.2 _ sn).1 (a.2.2 _ mn).2 (b.2.2 _ mn).2 le ?_
    by_cases eq : V.app p n = openPad V
    · rw [eq,pad_zero len cat]
      exact fun _ m => (V.laws.empty_spec _ m).elim
    rw [pad _ nk eq]
    exact fun _ m => m
  exact (read _ mk).mp (alln _ mk) (fun _ h => h)

def TightRecipes (V : ZFCModel.{0}) (J H R D₀ h Z : V.obj) :=
  RecipeCovers V J H R D₀ Z ∧ LengthGraph V J h ∧ ∀ m : N V, 0 < m →
    ∃ s, Totals V h (V.app D₀ m.val) s ∧ PrefixCeiling V s (frac 1 m)

theorem tight_recipes (book : OpenBook V S c J H)
    (sp : RecipeSpace V J R) (sub : V.sub Z S) (null : LebesgueLengthNull V Z) :
    ∃ w h, TightRecipes V J H R w h Z := by
  obtain ⟨K,h,cat,len,price⟩ := null
  have eq : K=J := V.laws.ext _ _ fun i => (cat i).trans (book.1 i).symm
  subst K
  obtain ⟨t,rel⟩ := V.relate V.omega R (push h (push Z (push V.one (V.env V.empty))))
    (fun z => IntervalHits V (z 3) (z 1) ∧ (z 0 = z 5 ∨ ∃ s q,
      RawCharges V (z 2) (z 1) s ∧ q = V.ordered (z 4) (z 0) ∧ PrefixCeiling V s q))
    (by repeat' first | apply dIntervalHits | apply dRawCharges | apply dPrefixCeiling | apply D.orderedEq | apply D.some | apply D.both | apply D.either | apply D.equal)
  change V.Rel V.omega R t (fun n p => IntervalHits V Z p ∧ (n = V.empty ∨ ∃ s q,
    RawCharges V h p s ∧ q = V.ordered V.one n ∧ PrefixCeiling V s q)) at rel
  obtain ⟨w,mw,pick⟩ := select rel (by
    intro n mn
    by_cases e : n=V.empty
    · obtain ⟨p,_,mp,a,_⟩ := price _ (1:N V).num (N.pos.mp N.one_pos)
      exact ⟨_,(sp p).mpr mp,a,.inl e⟩
    obtain ⟨p,s,mp,a,b,d⟩ := price _ mn e
    exact ⟨_,(sp p).mpr mp,a,.inr ⟨s,_,b,rfl,d⟩⟩)
  refine ⟨w,h,⟨sp,mw,?_⟩,len,?_⟩
  · intro n mn z mz
    have mp := (sp _).mp (mw.2 _ mn).1
    obtain ⟨f,cov⟩ := interval_hits_cover sub book mp (pick _ mn).1
    obtain ⟨i,mi,hit⟩ := cov.2 z mz
    rw [cov.1.2.2 _ mi] at hit
    exact ⟨i,mi,hit⟩
  intro m hm
  obtain ⟨s,q,cs,rfl,bd⟩ := (pick _ m.num).2.resolve_left (N.pos.mp hm)
  exact ⟨s,(raw_length_totals len ((sp _).mp (mw.2 _ m.num).1)).mp cs,bd⟩

end
end IU11122
