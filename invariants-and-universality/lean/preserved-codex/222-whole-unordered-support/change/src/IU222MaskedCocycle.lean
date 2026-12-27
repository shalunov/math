import IU222SignedRows
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {x C E r s : Real M} {P : Real M → Prop}
    {F : N M → Real M → Real M} {U T : N M → Real M → N M}
    {D₀ : N M → N M → Real M → N M → N M}
    {n m B w h a i j : N M}

/-- A square has one initial horizontal identification r ↔ s and one
path in each column. No independent ordering is chosen at a child. -/
def Aligned (x E : Real M) (G : M.obj) (n : N M) (r s : Real M) (i j : N M) :=
  Edge x E r s ∧ i < n ∧ j < n ∧ mate G n r s i = j ∧ mate G n s r j = i ∧
    degree (rep G r i) = degree (rep G s j)

theorem initial_pair (o : Obstruction x n G C E) (e : Edge x E r s) (l : i < n) :
    Aligned x E G n r s i (mate G n r s i) :=
  ⟨e,l,(matching o e l).1,rfl,inverse_match o e l,(matching o e l).2⟩

theorem Aligned.rev (z : Aligned x E G n r s i j) : Aligned x E G n s r j i :=
  ⟨z.1.rev,z.2.2.1,z.2.1,z.2.2.2.2.1,z.2.2.2.1,z.2.2.2.2.2.symm⟩

theorem align_square (o : Obstruction x n G C E) (z : Aligned x E G n r s i j)
    {u v : Real M} (p : Edge x E r u) (q : Edge x E s v) :
    Aligned x E G n u v (mate G n r u i) (mate G n s v j) := by
  let a := (p.rev.comp z.1).comp q
  have t := initial_pair o a (matching o p z.2.1).1
  rw [compose_match o p a z.2.1,← compose_match o z.1 q z.2.1,z.2.2.2.1] at t
  exact t

theorem aligned_trace (o : Obstruction x n G C E) (f : Signals M F)
    (sys : Symmetries x m F) (u : Regular G x E n r) (v : Regular G x E n s)
    (z : Aligned x E G n r s i j) (l : Allowed m w h) :
    Aligned x E G n (follow F w h r) (follow F w h s)
      (traceLabel G n F w h i r) (traceLabel G n F w h j s) :=
  align_square o z (trace_regular f sys u l).1 (trace_regular f sys v l).1

def MovingLabel (G : M.obj) (n : N M) (F : N M → Real M → Real M) (w i : N M)
    (r : Real M) (t : N M) :=
  iter i (fun h l => mate G n (follow F w h r) (follow F w (S h) r) l) t

theorem actual_labels (o : Obstruction x n G C E) (f : Signals M F)
    (sys : Symmetries x m F) (z : Regular G x E n r) (l : i < n) (v : Allowed m w h) :
    MovingLabel G n F w i r h = traceLabel G n F w h i r := by
  let J := fun t j => mate G n (follow F w t r) (follow F w (S t) r) j
  have g : Step J := fun t j => mateD G n (followD f (Num.const _) t (RV.const _))
    (followD f (Num.const _) t.s (RV.const _)) j
  refine D.ind (r:=fun t => Allowed m w t → iter i J t = traceLabel G n F w t i r)
    ?_ ?_ ?_ h v
  · let t := Num.norm (V.root M)
    exact (allowedD m w t).imp ((Num.iter (s:=fun _ => J) (Num.const i) t
      (g (Num.norm (V.last _)).up (Num.norm (V.last _)))).eq
      (traceLabelD G n f (Num.const _) t (Num.const _) (RV.const _)))
  · intro _
    rw [iter_zero i g,trace_start o f z l]
  intro t q e
  rw [iter_succ i g,q e.prev,trace_step o f sys z l e]
  unfold J
  rw [follow_s f]

theorem masked_trace (o : Obstruction x n G C E) (f : Signals M F)
    (sys : Symmetries x m F) (v : RisingRows m F) (z : Regular G x E n r)
    (l : i < n) (a : Allowed m w h) :
    let s := addBits r (payload x)
    let j := mate G n r s i
    Aligned x E G n (follow F w h r) (follow F w h s)
      (MovingLabel G n F w i r h) (MovingLabel G n F w j s h) ∧
      bx (bit (follow F w h r) 0) (bit (follow F w h s) 0) = bit x h := by
  intro s j
  obtain ⟨e,u,_⟩ := payload_edge z
  have g : Aligned x E G n r s i j := initial_pair o e l
  rw [actual_labels o f sys z l a,actual_labels o f sys u g.2.2.1 a]
  exact ⟨aligned_trace o f sys z u g a,(paired_trace f v x r a).root⟩

end IU222FO.Decode
