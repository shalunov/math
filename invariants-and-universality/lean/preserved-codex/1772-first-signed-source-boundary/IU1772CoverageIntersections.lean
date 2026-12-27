import IU1772CoverageActivate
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

/-! One name for all original trimmed rows, using their actual ground
cofinalities. Two distinct rows meet in an old internally short set. -/

def trimTable (M C n t e : ZFSet.{u}) :=
  pairSep (fun a p => split M a fun j z => Traced M n j z p) (prod e t) C

def traceTest {A : Type (u+1)} {ctx : Env M A} {d l m s : A → ZFSet.{u}}
    (W : Space M) (hn : Slot ctx d) (hj : Slot ctx l) (hz : Slot ctx m) (hp : Slot ctx s) :
    Test ctx (fun v => Traced M (d v) (l v) (m v) (s v)) :=
  (Test.cofinality W hz hn).and (rowsTest W hp (fun v _ _ _ g => pair (l v) (m v) ∈ g)
    (Test.edge W hj.up.up.up.up hz.up.up.up.up Slot.new))

theorem trimTable_mem (W : Space M) (hc : C ∈ M) (hn : n ∈ M) (ht : t ∈ M) (he : e ∈ M) :
    trimTable M C n t e ∈ M := by
  have v := two hn ht
  exact relation W (W.prod he ht) hc v _ (splitTest W Slot.new.up (fun v j z => Traced M n j z v.1)
    (traceTest W (parameter v 0).up.up.up.up Slot.new.up Slot.new Slot.new.up.up))

def TrimRead (P : InternalForcing M) (G : Set P.Conditions) (n t e R : ZFSet.{u}) :=
  R ⊆ prod e t ∧ ∀ j ∈ e, ∀ z ∈ t, pair j z ∈ R ↔
    Cof M z n ∧ ∃ p ∈ G, LowerPoint M j z p.val

theorem trimTable_read (W : Space M) (ht : t ∈ M) (he : e ∈ M)
    {G : Set P.Conditions} (hG : Generic P G)
    {Z : Code P} (rd : ReadsTable P (trimTable M P.carrier n t e) Z) :
    TrimRead P G n t e (Z.get G) := by
  constructor
  · intro x hx
    obtain ⟨p,_,m⟩ := (rd hG _).mp hx
    exact (rel_pair.mp m).1
  intro j hj z hz
  rw [rd hG]
  constructor
  · rintro ⟨p,hp,m⟩
    have a := (split_iff.mp (rel_pair.mp m).2.2).2.2
    exact ⟨a.1,p,hp,a.2⟩
  · rintro ⟨c,p,hp,m⟩
    exact ⟨p,hp,rel_pair.mpr ⟨pair_mem_prod.mpr ⟨hj,hz⟩,p.property,
      split_iff.mpr ⟨W.down he hj,W.down ht hz,c,m⟩⟩⟩

def LockedIntersections (M n t e R : ZFSet.{u}) :=
  ∀ j ∈ e, ∀ k ∈ e, j ≠ k →
    ∃ a ∈ M, SmallIn M n a ∧ payload t R j ∩ payload t R k = a

variable (d : Data M D L V T E J X Y) (hi : i ∈ D) (l : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d) hi
include l

theorem shared_points {G : Set (P₀).Conditions} (hG : Generic P₀ G)
    (read : TrimRead P₀ G n t e R) (hj : j ∈ e) (hk : k ∈ e) (ne : j ≠ k)
    {p : (P₀).Conditions} (gp : p ∈ G) (aj : Active M j p.val) (ak : Active M k p.val)
    (hz : z ∈ t) :
    pair j z ∈ R ∧ pair k z ∈ R ↔
      Cof M z n ∧ LowerPoint M j z p.val ∧ LowerPoint M k z p.val := by
  rw [read.2 j hj z hz,read.2 k hk z hz]
  constructor
  · rintro ⟨⟨c,u,gu,hu⟩,_,v,gv,hv⟩
    obtain ⟨w,gw,wu,wv⟩ := hG.directed gu gv
    obtain ⟨s,_,sp,sw⟩ := hG.directed gp gw
    have st {x y : (P₀).Conditions} (m : (P₀).le x y) := ((d.order_iff hi l).mp m).2.2
    have r := lower_mono (st ((P₀).trans sw wu)) hu
    have a := lower_mono (st ((P₀).trans sw wv)) hv
    exact ⟨c,locked_points (st sp) aj ak ne r a⟩
  · rintro ⟨c,r,a⟩
    exact ⟨⟨c,p,gp,r⟩,c,p,gp,a⟩

theorem old_intersections {G : Set (P₀).Conditions} (hG : Generic P₀ G)
    (read : TrimRead P₀ G n t e R) : LockedIntersections M n t e R := by
  intro j hj k hk ne
  obtain ⟨q,gq,u⟩ := active_in_filter d hi l hj hG
  obtain ⟨r,gr,v⟩ := active_in_filter d hi l hk hG
  obtain ⟨p,gp,pq,pr⟩ := hG.directed gq gr
  have aj := active_mono ((d.order_iff hi l).mp pq).2.2 u
  have ak := active_mono ((d.order_iff hi l).mp pr).2.2 v
  obtain ⟨a,ha,f,hf,b,hb,g,hg,ep,_,lo,_⟩ := (d.site_iff hi l).mp p.property
  have W := d.space
  have hn := W.down d.bound l.1
  obtain ⟨jm,sm⟩ := lo.2.2.2 j hj
  have km := (lo.2.2.2 k hk).1
  let X := ZFSet.sep (fun z => Cof M z n) (payload t g j ∩ payload t g k)
  have pars := two hn d.dom
  have xm : X ∈ M := sep_mem W (inter_mem W jm km) pars _ (Test.cofinality W input (parameter pars 0))
  refine ⟨X,xm,small_sub W hn sm xm (fun _ m => (mem_inter.mp (mem_sep.mp m).1).1),?_⟩
  apply ZFSet.ext
  intro z
  rw [mem_inter,mem_sep,mem_inter,payload_iff,payload_iff,payload_iff,payload_iff]
  by_cases hz : z ∈ t
  · have h := shared_points d hi l hG read hj hk ne gp aj ak hz
    rw [ep,LowerPoint,LowerPoint,rows_iff,rows_iff] at h
    simp only [and_iff_right ha,and_iff_right hf,and_iff_right hb,and_iff_right hg] at h
    simp only [and_iff_right hz,h,and_comm (a := Cof M z n)]
  simp only [hz,false_and]

end MixedBV.Ground.Relative.Native.Signed
end
