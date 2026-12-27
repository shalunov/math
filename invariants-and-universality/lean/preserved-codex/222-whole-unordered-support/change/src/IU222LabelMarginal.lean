import IU222DyadicLikelihood
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


namespace Likelihood
set_option maxHeartbeats 10000000
variable {G : M.obj} {T : N M → Real M → N M} {x r s E C : Real M}
    {n k m l b i j a : N M} {f : Fn M} {P Q : Real M → Prop} {X Y : Real M → Real M}


def Test (k : N M) (f : Fn M) (G : M.obj) (w : N M) (s : Real M) :=
  InCyl (rep G (residual k s) (label k f s)) w

theorem testD (h : Chart k f) (G : M.obj) : ChoiceDef M (Test k f G) :=
  fun i r => inCylD (repD G (residualD k r) (labelD h r)) i

theorem test_measured (G : M.obj) (T : N M → Real M → N M)
    {w : N M} (e : observe k f (received G T) r = observe k f (received G T) s) :
    Test k f G w r ↔ Test k f G w s := by
  have a : rep G (residual k r) (label k f r) = rep G (residual k s) (label k f s) :=
    (record_eq e).1
  rw [Test,Test,a]

theorem residual_thin (ad : AD M) (h : Chart k f) (p : Region M P) (y : Thin P b) :
    Thin (fun s => P (residual k s)) b := by
  let J := fun w => index f (pow k) w
  let B := fun w => TaggedCell k f (J w) P
  have j : Inside J := index_in h.1 _
  have d : ChoiceDef M B :=
    fun w r => ((labelD h r).eq ((FnV.fixed j).call w)).and (p (residualD k r))
  have v (w) (l : Level k w) : Thin (B w) (plus b k) := by
    rw [IU823FO.comm b k]
    exact tagged_cost_up h (h.2.recovers l).1 y
  exact (word_union ad d v).sub fun r z => ⟨_,⟨r,rfl⟩,rfl,z⟩

theorem test_thin (ad : AD M) (o : Obstruction x n G C E) (h : Chart k f)
    {w : N M} (v : Thin (Seen G E n w) b) :
    Thin (fun s => Domain k f n E s ∧ Test k f G w s) b := by
  apply (residual_thin ad h (fun r => seenD _ _ _ (Num.const _) r) v).sub
  rintro s ⟨⟨l,z⟩,t⟩
  exact ⟨_,good_value o.borel (clear_good acts z),_,l,t⟩

theorem thin_cell (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    {W : Real M → Prop} (v : Region M W)
    (e : ∀ r s, Y r = Y s → (W r ↔ W s))
    (g : Thin (fun s => P s ∧ W s) (plus b (S (S a)))) (l w : N M) :
    Thin (fun s => P s ∧ W s ∧ Cyl (X s) l = w ∧ ¬Over P X Y a l w (Y s)) (plus b l) := by
  let Q := fun s => (P s ∧ W s) ∧ ¬Over P X Y a l w (Y s)
  let Z := digitTest X (digitQuery 0 l 0 w)
  have q : Region M Q := fun r => ((p r).and (v r)).and
    (overD p x y (Num.const _) (Num.const _) (Num.const _) (y r)).neg
  have z : Region M Z := fun r => digitTests x (Num.const _) r
  have t : MeasuredBy (History P X (Cyl (tag 0) 0)) Y Q := by
    refine ⟨fun r u => ⟨u.1.1,?_⟩,fun r s i j u => ?_⟩
    · intro j l
      rw [Cyl,lo_tab] at l; exact (lt0 _ l).elim
    unfold Q; rw [u,e r s u,and_iff_right i.1,and_iff_right j.1]
  have u : MassLE (fun r => Q r ∧ Z r) Q (pow l) (pow a) :=
    posterior_upper ad p x y (digitTests x) q t (fun _ d => d.2)
  apply (thin_ratio (fun r => (q r).and (z r)) q u (g.sub (fun _ => And.left))).sub
  rintro s ⟨b,c,h,m⟩
  exact ⟨⟨⟨b,c⟩,m⟩,(initial_digit X l w s).mpr h⟩

end Likelihood
end IU222FO.Decode
