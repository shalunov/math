import IU222PosteriorEnergy
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {G : M.obj} {T : N M → Real M → N M} {E : Real M}
  {k n b d : N M} {f : Fn M}

def StrongReads (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) :=
  UniformAE k f n (fun i r => Late (Domain k f n E) (residual k)
    (observe k f (received G T)) b d r (received G T i r))

/-- High readings for whole blocks on the accepted product are sufficient
for the original numerical predictor. The common exceptional set is on
the original unrestricted input tape. -/
theorem eventual_of_late (ad : AD M) (h : Chart k f) (a : n ≤ pow k)
    (t : Indices M T) (l : 0 < d) (z : StrongReads k f G E n T b d) :
    Eventual G n := by
  let P := Domain k f n E
  let Y := observe k f (received G T)
  have p : Region M P := domainD h n E
  have x : SignalD M (residual k) := residualD k
  have y : SignalD M Y := observeD h (receivedD G t)
  let Q := fun i r => Late P (residual k) Y b d r (received G T i r)
  have u : ChoiceDef M Q := fun i r => lateD p x y b d r (receivedD G t i r)
  refine ⟨T,_,t,best_predictor p x y b d,?_⟩
  apply ((uniform_iff ad h a u).mp z).imp
  intro r v i w
  exact late_accurate ad p x y l (v i w)

def MissedBlocks (k : N M) (f : Fn M) (G : M.obj) (E : Real M) (n : N M)
    (T : N M → Real M → N M) (b d : N M) (s : Real M) :=
  Domain k f n E s ∧ ∀ j, ∃ m, j ≤ m ∧
    ¬HighBlock (Domain k f n E) (residual k) (observe k f (received G T))
      b d m (residual k s) (observe k f (received G T) s)

theorem missed_positive (ad : AD M) (h : Chart k f) (a : n ≤ pow k)
    (t : Indices M T) (l : 0 < d) (z : ¬Eventual G n)
    (E : Real M) (b : N M) (v : AE M (Safe E)) :
    ¬Vanishes (MissedBlocks k f G E n T b d) := by
  let P := Domain k f n E
  let Y := observe k f (received G T)
  have p : Region M P := domainD h n E
  have x : SignalD M (residual k) := residualD k
  have y : SignalD M Y := observeD h (receivedD G t)
  have q : Region M (fun s => P s → Late P (residual k) Y b d (residual k s) (Y s)) :=
    fun r => (p r).imp (lateD p x y b d (x r) (y r))
  intro m
  apply z
  apply eventual_of_late (G:=G) (E:=E) (b:=b) ad h a t l
  have u : AE M (fun s => P s → Late P (residual k) Y b d (residual k s) (Y s)) := by
    apply (raw_law ad q).mpr
    intro i
    apply (m i).sub
    intro r e
    refine ⟨byContradiction fun z => e (fun f => (z f).elim),fun j => ?_⟩
    obtain ⟨w,g⟩ := not_forall.mp (fun l => e (fun _ => ⟨j,l⟩))
    exact ⟨w,byContradiction fun z => g (fun f => (z f).elim),fun f => g (fun _ => f)⟩
  have w : UniformAE k f n (fun _ r => Safe E r) :=
    (uniform_iff (Q:=fun _ r => Safe E r) ad h a (fun _ r => clearD acts E r)).mpr
      (v.imp fun _ e _ _ => e)
  exact (w.both u).imp fun _ g c => g.2 ⟨c,g.1 c⟩

end IU222FO.Decode
