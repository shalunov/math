import IU11121ProductSyntax
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

theorem rel_all {H : V.obj → V.obj → Prop} (h : V.Rel a b t H) (m n) :
    V.atPair t m n ↔ V.mem m a ∧ V.mem n b ∧ H m n := by
  constructor
  · intro z
    obtain ⟨u,v,hu,hv,eq⟩ := h.1 _ z
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    exact ⟨hu,hv,(h.2 _ _ hu hv).mp z⟩
  exact fun p => (h.2 _ _ p.1 p.2.1).mpr p.2.2

theorem rel_sub {H : V.obj → V.obj → Prop} (h : V.Rel a b t H)
    (pr : ProdSet V.toSets a b u) : V.sub t u :=
  fun z hz => (pr z).mpr (h.1 _ hz)

structure Tables (V : ZFCModel.{0}) (i p Q s f T A B D J C : V.obj) : Prop where
  mf : V.Map f s V.omega
  inj : V.InjOn f s
  full : ∀ n, V.mem n T ↔ V.mem n V.omega ∧ V.atPair f p n
  left : V.Rel V.omega Q A (fun n q => ∃ a, V.atPair f a n ∧ Probe V i a q true)
  right : V.Rel V.omega Q B (fun n q => ∃ a, V.atPair f a n ∧ Probe V i a q false)
  diff : V.Rel V.omega Q D (fun n q => ∃ m l a d e, q = V.ordered m l ∧
    V.atPair f e n ∧ V.atPair f a m ∧ V.atPair f d l ∧ Diff V.toSets a d e)
  joins : V.Rel V.omega V.omega J (fun n m => ∃ a j,
    V.atPair f a n ∧ V.atPair f j m ∧ V.sub j s ∧ Combines V a j)
  child : V.Rel V.omega V.omega C (fun m l => ∃ j e, V.atPair f j m ∧ V.atPair f e l ∧ V.mem e j)

theorem compile_tables (V : ZFCModel.{0}) (i p Q : V.obj) {s : V.obj} (sm : V.AtMost s V.omega) :
    ∃ f T A B D J C, Tables V i p Q s f T A B D J C := by
  obtain ⟨f,mf,inj⟩ := sm
  obtain ⟨T,full⟩ := V.cut V.omega (push f (V.env p))
    (fun z => V.atPair (z 1) (z 2) (z 0)) (by sets16410)
  obtain ⟨A,left⟩ := V.relate V.omega Q (push f (V.env i))
    (fun z => ∃ a, V.atPair (z 2) a (z 0) ∧ Probe V (z 3) a (z 1) true)
    (by unfold Probe; simp only [↓reduceIte]; sets16410)
  obtain ⟨B,right⟩ := V.relate V.omega Q (push f (V.env i))
    (fun z => ∃ a, V.atPair (z 2) a (z 0) ∧ Probe V (z 3) a (z 1) false)
    (by unfold Probe; simp only [Bool.false_eq_true, ↓reduceIte]; sets16410)
  obtain ⟨D,diff⟩ := V.relate V.omega Q (V.env f)
    (fun z => ∃ m l a d e, z 1 = V.ordered m l ∧ V.atPair (z 2) e (z 0) ∧
      V.atPair (z 2) a m ∧ V.atPair (z 2) d l ∧ Diff V.toSets a d e)
    (by unfold Diff; sets16410)
  obtain ⟨J,joins⟩ := V.relate V.omega V.omega (push f (V.env s))
    (fun z => ∃ a j, V.atPair (z 2) a (z 0) ∧ V.atPair (z 2) j (z 1) ∧ V.sub j (z 3) ∧
      Combines V a j) (by unfold Combines; sets16410)
  obtain ⟨C,child⟩ := V.relate V.omega V.omega (V.env f)
    (fun z => ∃ j e, V.atPair (z 2) j (z 0) ∧ V.atPair (z 2) e (z 1) ∧ V.mem e j) (by sets16410)
  exact ⟨f,T,A,B,D,J,C,mf,inj,full,left,right,diff,joins,child⟩

variable (tb : Tables V i p Q s f T A B D J C)
include tb
theorem Tables.equal (e₁ : V.atPair f a n) (e₂ : V.atPair f d n) : a = d :=
  tb.inj _ _ (pair_domain tb.mf e₁).1 (pair_domain tb.mf e₂).1
    ((map_at tb.mf e₁).trans (map_at tb.mf e₂).symm)

theorem Tables.child_at (jm : V.atPair f j m) (js : V.sub j s) (v : V.obj) :
    (∃ l, V.atPair C m l ∧ V.mem l v) ↔ ∃ e, V.mem e j ∧ V.mem (V.app f e) v := by
  constructor
  · rintro ⟨l,h,hv⟩
    obtain ⟨_,_,r,e,rm,el,er⟩ := (rel_all tb.child _ _).mp h
    obtain rfl := tb.equal jm rm
    exact ⟨e,er,(map_at tb.mf el).symm ▸ hv⟩
  rintro ⟨e,h,hv⟩
  have fe := tb.mf.2 _ (js _ h)
  exact ⟨_,(rel_all tb.child _ _).mpr ⟨(pair_domain tb.mf jm).2,fe.1,_,_,jm,fe.2,h⟩,hv⟩

end
end IU11121.Spectra
