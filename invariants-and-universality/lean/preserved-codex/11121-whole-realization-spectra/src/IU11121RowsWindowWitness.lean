import IU11121RowsWindowLogic
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU16410.CohenRealization
variable {O : Forcing.Order V.toSets} {M₀ : Presentation O} {G₀ : Set V.obj}
variable {ι : V.obj → W.obj}

open IU11121.InternalTree
variable {D₀ : MeasuredIteration V Z J} {H₁ T₁ E₁ : W.obj}

variable {φ ψ : Formula} {σ : ℕ → V.obj}

local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {Φ N car : V.obj} {book : ScaleBook D₀}

variable {R : V.obj} {st : Forcing.Stage V.toSets}

variable {X₀ S₀ B₀ F₀ p₀ h₀ a₀ p₁ S₁ B₁ F₁ h₁ a₁ : V.obj}

variable {P : Presentation O} {τ : V.obj}

variable {L₀ L₁ Y₀ Y₁ : V.obj}

variable {mi : V.mem i J} {Q₀ : Presentation (D₀.stages i).forcing}

open IU11122 (obs_congr obs_const obs_and obs_or obs_not obs_all obs_some obs_imp)

variable {P₀ Q₁ : V.obj → Prop} {Q₂ Q₃ : V.obj → V.obj → Prop}
variable {p₃ q₃ : Prop} {r₃ : V.obj → Prop}
variable {pt : WindowPoint V W ι J H H₁}

structure ReadContext (_pt : WindowPoint V W ι J H H₁) (X b c g μ : V.obj) : Prop where
  std : StandardApp V
  law : Data V J X b c g μ
  cnt : V.AtMost J V.omega
  cl : ProductClosed V X c H
  sub : V.sub H X

theorem Question.realized (q : Question V X I Q₂) :
    ∃ f, V.Map f I (V.power X) ∧
      ∀ i, V.mem i I → ∀ z, V.mem z X → (V.mem z (V.app f i) ↔ Q₂ i z) := by
  apply q.event_map
  obtain ⟨r,_,h⟩ := q
  intro i mi
  obtain ⟨a,d⟩ := V.cut X (push r (V.env i)) (fun e => V.atPair (e 1) (e 2) (e 0))
    (by sets16410)
  exact ⟨a,(V.laws.power_spec _ _).mpr (fun _ k => ((d _).mp k).1),
    fun z m => (d _).trans ((and_iff_right m).trans (h _ _ mi m))⟩

theorem ReadContext.some (ctx : ReadContext pt X b c g μ)
    (q : Question V X I Q₂) (cl : OnWindow V J H (fun z => ∃ i, V.mem i I ∧ Q₂ i z))
    (e : ∀ i, V.mem i I → ReadsAt pt (Q₂ i) (r₃ i)) :
    ReadsAt pt (fun z => ∃ i, V.mem i I ∧ Q₂ i z) (∃ i, V.mem i I ∧ r₃ i) := by
  obtain ⟨f,_,ev⟩ := q.realized
  obtain ⟨r,_,h⟩ := q
  obtain ⟨a,d⟩ := V.cut X (push I (V.env r))
    (fun u => ∃ i, V.mem i (u 1) ∧ V.atPair (u 2) i (u 0)) (by sets16410)
  have eq (z) (mz : V.mem z H) : V.mem z a ↔ ∃ i, V.mem i I ∧ Q₂ i z := by
    have m := ctx.sub _ mz
    exact (d _).trans ((and_iff_right m).trans
      (exists_congr fun i => and_congr_right fun mi => h i z mi m))
  have ca := (cl.congr (fun _ m => (eq _ m).symm)).clopen pt.bits
  have cf (i) (m : V.mem i I) : ClopenOn V J H (V.app f i) :=
    ((e _ m).1.congr (fun _ k => (ev _ m _ (ctx.sub _ k)).symm)).clopen pt.bits
  have tt := pt.some ctx.std ctx.law ctx.cnt ctx.cl ca cf (fun z mz =>
    (eq z mz).trans (exists_congr fun i => and_congr_right fun mi =>
      (ev _ mi _ (ctx.sub _ mz)).symm))
  have ee (i) (mi : V.mem i I) : ReadsAt pt (fun z => V.mem z (V.app f i)) (r₃ i) :=
    (e _ mi).congr (fun _ k => (ev _ mi _ (ctx.sub _ k)).symm) Iff.rfl
  have tr : ReadsAt pt (fun z => V.mem z a) (∃ i, V.mem i I ∧ r₃ i) :=
    ⟨cl.congr fun _ k => (eq _ k).symm,
      tt.trans (exists_congr fun i => and_congr_right fun mi => (ee _ mi).2)⟩
  exact tr.congr eq Iff.rfl

theorem ReadContext.all (ctx : ReadContext pt X b c g μ)
    (q : Question V X I Q₂) (cl : OnWindow V J H (fun z => ∀ i, V.mem i I → Q₂ i z))
    (e : ∀ i, V.mem i I → ReadsAt pt (Q₂ i) (r₃ i)) :
    ReadsAt pt (fun z => ∀ i, V.mem i I → Q₂ i z) (∀ i, V.mem i I → r₃ i) := by
  have equiv (r : V.obj → Prop) :
      (¬ ∃ i, V.mem i I ∧ ¬ r i) ↔ ∀ i, V.mem i I → r i :=
    ⟨fun no i mi => Classical.byContradiction fun k => no ⟨i,mi,k⟩,
      fun p ⟨i,m,n⟩ => n (p _ m)⟩
  have w := cl.neg.congr (Q₁:=fun z => ∃ i, V.mem i I ∧ ¬Q₂ i z)
    (fun _ _ => (not_congr (equiv _).symm).trans not_not)
  exact (ctx.some q.neg w (fun i m => (e i m).neg)).neg.congr
    (fun _ _ => equiv _) (equiv _)

end
end IU11121.Spectra.FreshRows
