import IU11121TraceWords
set_option maxHeartbeats 12000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra
open IU11121.ProductSpace
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F I J K L X Y Z Q μ ν ρ : V.obj}

open IU11121.Extension IU11121.Forcing IU16410.CohenRealization

theorem count_rows (pr : ProdSet V.toSets k V.omega j) (sj : V.sub s j)
    (sm : V.AtMost s V.omega) :
    ∃ l, V.sub l k ∧ V.AtMost l V.omega ∧ ∀ i, ProdSet V.toSets l V.omega i →
      V.sub s i ∧ V.sub i j := by
  obtain ⟨l,hl⟩ := V.cut k (V.env s) (fun e => ∃ n, V.atPair (e 1) (e 0) n) (by sets16410)
  obtain ⟨R,hR⟩ := V.relate l s (V.env s) (fun e => ∃ n, e 1 = V.ordered (e 0) n)
    (by sets16410)
  have small : V.AtMost l s := by
    apply disjoint_codes hR
    · intro z m
      obtain ⟨_,n,hn⟩ := (hl z).mp m
      exact ⟨V.ordered z n,hn,n,rfl⟩
    rintro a d w _ _ _ ⟨_,u⟩ ⟨_,v⟩
    exact (ordered_inj (M := V) (u.symm.trans v)).1
  refine ⟨l,fun z m => ((hl z).mp m).1,ZFCModel.trans small sm,?_⟩
  intro i pi
  constructor
  · intro z m
    obtain ⟨a,n,ma,mn,rfl⟩ := (pr z).mp (sj _ m)
    exact (prod_mem pi).mpr ⟨(hl _).mpr ⟨ma,n,m⟩,mn⟩
  intro z m
  obtain ⟨a,n,ma,mn,rfl⟩ := (pi z).mp m
  exact (prod_mem pr).mpr ⟨((hl _).mp ma).1,mn⟩

theorem row_lens {b' : V.obj} (alg : Algebra V j x b) (cut : Algebra V i y b')
    (sub : V.sub i j) : ∃ h p, Lens V j x i y h p ∧ Restricts V x i p := by
  obtain ⟨R,hR⟩ := V.relate i j (V.env i) (fun z => z 0 = z 1) (by sets16410)
  obtain ⟨h,mh,sel⟩ := select hR (fun z hz => ⟨z,sub _ hz,rfl⟩)
  have id (z) (m : V.mem z i) : z = V.app h z := sel z m
  obtain ⟨p,mp,view⟩ := project_map alg.1 cut.1 mh
  refine ⟨h,p,⟨mh,?_,mp,view⟩,fun r hr z hz => (view r hr z hz).trans
    (congrArg _ (id z hz).symm)⟩
  intro a d ha hd eq
  exact (id a ha).trans (eq.trans (id d hd).symm)

variable (old : Construction V k j x b c f g)
  (P : Presentation (randomOrder V.laws old.complete.2.2.2.1))
  {G : Set V.obj} (gen : Generic (randomOrder V.laws old.complete.2.2.2.1) G)

/-- A genuinely generic random subextension on countably many full rows,
with literal trace of the full generic and equality of the ground laws. -/
theorem subextension (sj : V.sub s j) (sm : V.AtMost s V.omega) :
    ∃ (l : V.obj) (W' : ZFCModel.{0}) (S : RandomOver V W' l) (p : V.obj),
      V.sub s S.bits ∧ Subproduct (randomOver old.complete P gen) S p ∧
      CodeSupport S ∧ (Countable V.obj → Countable W'.obj) := by
  obtain ⟨l,lk,lm,bounds⟩ := count_rows old.1 sj sm
  obtain ⟨i,y,b',c',f',g',newp⟩ := internal_product V l
  obtain ⟨si,ij⟩ := bounds i newp.1
  obtain ⟨h,p,lens,res⟩ := row_lens old.asData.alg newp.asData.alg ij
  obtain ⟨B⟩ := random_code (V := V) newp.complete.2.2.2.1
  have small := trace_generic old.asData newp.asData lens gen B
  refine ⟨l,_,randomOver newp.complete B small,p,si,⟨lk,lm,ij,
    lens.meas old.asData newp.asData,res,?_⟩,bank_support newp.complete B small,
    fun _ => extension_countable B small⟩
  intro a t ma pre
  exact ⟨(lens.law old.asData newp.asData ma pre).2,(in_filter P gen t).trans
    ((trace_accepts (G := G) ma pre).symm.trans (in_filter B small a).symm)⟩

end
end IU11121.Spectra
