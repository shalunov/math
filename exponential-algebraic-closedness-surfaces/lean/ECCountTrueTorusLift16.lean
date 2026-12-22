module
public import ECCountSliceThickening16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
open StrictCone.Freeze15 StrictCone.Freeze15.Rows StrictCone.OrdLift16 StrictCone.FlatSlice16
variable {a h k n:ℕ}
def FractionOn (S:Set (Vec a))(f:Vec a→ℂ):Prop:=∃g h:Vec a→ℂ,Poly g∧Poly h∧∀p∈S,h p≠0∧f p*h p=g p
theorem FractionOn.of_poly (S:Set (Vec a)){f:Vec a→ℂ}(pf:Poly f):FractionOn S f:=
 ⟨f,fun _=>1,pf,.c 1,fun _ _=>⟨one_ne_zero,mul_one _⟩⟩
theorem FractionOn.add {S:Set (Vec a)}{f g:Vec a→ℂ}(hf:FractionOn S f)(hg:FractionOn S g):FractionOn S (fun x=>f x+g x):=by
  obtain ⟨a,b,ap,bp,eq⟩:=hf;obtain ⟨c,d,cp,dp,eq'⟩:=hg
  refine ⟨_,_,(ap.mul dp).add (cp.mul bp),bp.mul dp,fun x hx=>⟨mul_ne_zero (eq x hx).1 (eq' x hx).1,?_⟩⟩
  dsimp only;rw [←(eq x hx).2,←(eq' x hx).2];ring
theorem FractionOn.mul {S:Set (Vec a)}{f g:Vec a→ℂ}(hf:FractionOn S f)(hg:FractionOn S g):FractionOn S (fun x=>f x*g x):=by
  obtain ⟨a,b,ap,bp,eq⟩:=hf;obtain ⟨c,d,cp,dp,eq'⟩:=hg
  refine ⟨_,_,ap.mul cp,bp.mul dp,fun x hx=>⟨mul_ne_zero (eq x hx).1 (eq' x hx).1,?_⟩⟩
  dsimp only;rw [←(eq x hx).2,←(eq' x hx).2];ring
theorem FractionOn.compose {ι:Type}{S:Set (Vec a)}(F:Vec a→ι→ℂ)(hF:∀j,FractionOn S (fun x=>F x j))
    {f:(ι→ℂ)→ℂ}(p:Poly f):FractionOn S (f∘F):=by
  induction p with
  | c c=>exact of_poly _ (.c c)
  | x j=>exact hF j
  | add _ _ h g=>exact h.add g
  | mul _ _ h g=>exact h.mul g
theorem FractionOn.mon_read (S:Set (Vec a))(M:Rows n k)(proj:Fin k→Fin a)
    (nt:∀p∈S,Torus (p∘proj))(j:Fin n):FractionOn S (fun p=>monMap M (p∘proj) j):=by
  obtain ⟨g,h,pg,ph,ev⟩:=clear_pair M (Poly.x (Sum.inr j:Coord n))
  let η (p:Vec a):Coord k→ℂ:=Sum.elim 0 (p∘proj)
  have pp (i:Coord k):Poly (fun p=>η p i):=by cases i with | inl i=> exact .c _ | inr i=>exact .x _
  refine ⟨g∘η,h∘η,pg.comp η pp,ph.comp η pp,fun p hp=>?_⟩
  exact ev ((0:Vec k),p∘proj) (nt p hp)

def resAdd (u:Vec ((n+h)+k)):Vec n:=fun i=>u ((i.castAdd h).castAdd k)
def resH (u:Vec ((n+h)+k)):Vec h:=fun i=>u ((i.natAdd n).castAdd k)
def resS (u:Vec ((n+h)+k)):Vec k:=fun i=>u (i.natAdd (n+h))
def resBack (B:Rows n h)(D:Rows n k)(u:Vec ((n+h)+k)):Point n:=(resAdd u,monMap B (resH u)*monMap D (resS u))
theorem res_read (H:Rows h n)(S:Rows k n)(p:Point n):
    resAdd (residualSlot H S p)=p.1 ∧resH (residualSlot H S p)=monMap H p.2 ∧
    resS (residualSlot H S p)=monMap S p.2:=by
  refine ⟨funext (fun i=>?_ ),funext (fun i=>?_),funext (fun i=>?_)⟩ <;> simp only [resAdd,resH,resS,residualSlot,mixedSlot,Fin.append_left,Fin.append_right]

theorem closed_residual_lift (V:Set (Point n))(cv:ClosedG V)(H:Rows h n)(S:Rows k n)
    (B:Rows n h)(D:Rows n k)(cover:B*H+D*S=1)
    {u:Vec ((n+h)+k)} (mem:u∈residualTotal V H S)(hu:Torus (resH u))(su:Torus (resS u)):
    resBack B D u∈V:=by
  let U:Set (Vec ((n+h)+k)):={t|Torus (resH t) ∧Torus (resS t)}
  have orig (p:Point n)(hp:p∈V):resBack B D (residualSlot H S p)=p:=by
    obtain ⟨xa,ha,sa⟩:=res_read H S p
    apply Prod.ext xa
    change monMap B (resH _)*monMap D (resS _)=p.2
    rw [ha,sa,←mon_comp _ _ (cv.1 _ hp),←mon_comp _ _ (cv.1 _ hp),←mon_plus _ _ (cv.1 _ hp),cover,mon_one]
  have rr (i:Coord n):FractionOn U (fun t=>coords (resBack B D t) i):=by
    cases i with
    | inl j=>exact .of_poly _ (.x _)
    | inr j=>
      exact (FractionOn.mon_read U B (fun i=>(i.natAdd n).castAdd k) (fun _ h=>h.1) j).mul
        (FractionOn.mon_read U D (fun i=>i.natAdd (n+h)) (fun _ h=>h.2) j)
  apply cv.2 _ (fun j=>mul_ne_zero (mon_torus B hu j) (mon_torus D su j))
  intro f pf van
  obtain ⟨g,h,pg,ph,ev⟩:=FractionOn.compose (fun t=>coords (resBack B D t)) rr pf
  have gu:g u=0:=mem g pg (by
    rintro _ ⟨p,pv,rfl⟩
    have ht:residualSlot H S p∈U:=⟨(res_read H S p).2.1 ▸ mon_torus H (cv.1 _ pv),(res_read H S p).2.2 ▸ mon_torus S (cv.1 _ pv)⟩
    rw [←(ev _ ht).2];change f (coords (resBack B D (residualSlot H S p)))*_=0
    rw [orig p pv,van _ pv,zero_mul])
  exact (mul_eq_zero.mp ((ev _ ⟨hu,su⟩).2.trans gu)).resolve_right (ev _ ⟨hu,su⟩).1
end EAC.ResultI.Phase15
end


