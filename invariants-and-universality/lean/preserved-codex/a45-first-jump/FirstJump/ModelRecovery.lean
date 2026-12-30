import FirstJump.MinimumReceiver
import FirstJump.CodingReceiver
import FirstJump.Coding.Internal

/-! Section 6 of the non-lifted proof, including the quantifier order of
the last cone. Inputs here are the results of the earlier sections,
on model tapes and model indices. -/
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal RR.Internal.Reading
open FirstJump.AttainmentInternal FirstJump.RecoveryInternal FirstJump.CompactInternal
open FirstJump.ReadbackInternal FirstJump.CodingReceiver
open FirstJump.Coding.Internal (v plan Majorant GridDef leftTape left_join)
noncomputable section
namespace FirstJump.ModelRecovery
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500

def Adjoins (F : Real M → M.obj) :=
  OnCone (fun x => ∃ f E, F x = degree f ∧ Small E ∧
    ∀ r, ¬AllOpen E r → F (join x r) = degree (join f r))

abbrev Event (M : Model.{u}) :=
  N M → Real M → Real M → Real M → Real M → Prop

/-- The selected clipped event, evaluated at the candidate transformed
point. At an attaining tape this is the selected minimum. Other tapes
need not have that property. -/
def target (H : N M → Real M → N M → Fn M) (D : Event M)
    (T : Real M → Real M → Real M) (x z : Real M) : Row M :=
  fun n R s => D n (v (plan H) x R) s (T (leftTape R) z)

variable {F : Real M → M.obj} {H : N M → Real M → N M → Fn M}
variable {L P : Real M → Real M → Prop} {t y : Real M → Real M}
variable {T : Real M → Real M → Real M} {J : Graph M} {D : Event M}
variable {a l : N M} {Y : Real M} {G : Cuts M}

theorem recover_cone (ad : AD M) (map : DegreeMap F) (dom : OnCone (Internal.Above F))
    (add : Adjoins F) (grid : Majorant H)
    (dl : PredicateInModel L) (cl : Compact (fun X _ z => L X z))
    (min : OnCone (fun b => Least (L b) (t b) ∧ MartinLof b (t b)))
    (eq : OnCone (fun b => degree (y b) = degree b))
    (dp : PredicateInModel P) (choice : ∀ b, ∃ u, F (y b) = degree u ∧ P b u)
    (rows : Rows P a Y l t (fun n b s => D n b s (t b)))
    (dj : InModel J) (cj : Compact J)
    (order : ∀ o r, TLe r o → ∀ a b c e, MartinLof o b → Earlier a b →
      J r a c → J r b e → Earlier c e)
    (pre : ∀ o r, TLe r o → ∀ m, MartinLof o m → ∃ w, MartinLof o w ∧ J r w m)
    (unique : ∀ o r, TLe r o → ∀ z m, MartinLof o m → J r z m → T r z = m)
    (dt : ∀ x z, MartinLof x z → MapD (fun r => T r z))
    (ct : ∀ x z, MartinLof x z → ∀ h, Thin (fun r =>
      ¬HitInternal.ContinuousAt (fun b => T b z) r) h)
    (dg : Defined G) (op : OpenCuts G)
    (est : ∀ x z, MartinLof x z → ∀ X k, ∃ tag,
      Covers G tag x z (Cyl X k) (Cyl Y l) (target H D T x z) ∧
      Separates G tag x z (fun r => T r z)) :
    OnCone (Internal.AboveJump F) := by
  have h : GridDef H := grid.internal
  obtain ⟨B,g⟩ := MinimumReceiver.recover ad (graph_def h dl dj)
    (graph_compact h dl dj cl cj) dg op
  obtain ⟨b,m⟩ := min
  obtain ⟨c,ce⟩ := eq
  obtain ⟨d,p⟩ := onCone_inter (degree_cone h) (onCone_inter dom add)
  refine ⟨join (join B b) (join c d),fun x hx => ?_⟩
  have u := (join_l _ _).trans hx
  have v' := (join_r _ _).trans hx
  have bx := (join_r _ _).trans u
  have cx := (join_l _ _).trans v'
  obtain ⟨deg,⟨f₀,q,low⟩,f,E,e,small,ae⟩ := p x ((join_r _ _).trans v')
  have first := sections h bx m order pre
  obtain ⟨z,mz,k⟩ := g x ((join_l _ _).trans u) (fun R => by
    obtain ⟨z,l,p,_⟩ := first R
    exact ⟨z,l,p⟩)
  have tr (r s) (le : Least (graph H L J x (join r s)) z) :
      T r z = t (v (plan H) x (join r s)) := by
    have mr := (m _ (bx.trans (above h x (join r s)))).2
    exact unique (join x (join r s)) r ((join_l _ _).trans (join_r _ _)) _ _
      (CodingReceiver.random h mr) (attained first le)
  have rws : Rows (fun R u => Least (graph H L J x R) z ∧ P (v (plan H) x R) u)
      a Y l (fun R => t (v (plan H) x R)) (target H D T x z) := by
    intro R u hr
    obtain ⟨r,s,rfl⟩ := BoundInternal.split_exists R
    unfold target
    simp only [left_join,tr r s hr.1]
    exact rows _ _ hr.2
  have turing := low.trans ((degree_eq _ _).mp (q.symm.trans e)).1
  have read := k F (fun R => y (v (plan H) x R)) f E
    (fun R => P (v (plan H) x R)) a Y l (fun R => t (v (plan H) x R))
    (fun r => T r z) (target H D T x z) map turing
    (fun R => (ce _ (cx.trans (above h x R))).trans (deg R)) small ae
    (coded_predicate h dp x) (fun _ => choice _) rws tr (dt x z mz.1)
    (ct x z mz.1) (est x z mz.1)
  exact ⟨f,e,read.2.2⟩

end FirstJump.ModelRecovery
