import IU841Model844
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


theorem pref844 (x y i : M) : IU844.PrefixEq x y i ↔ IU822Internal.DiagProb.agrees y x i := by
  unfold IU822Internal.DiagProb.agrees
  simp only [memDef,app822]
  exact ⟨fun q _ j a => (q _ j a).symm,fun q _ j a => (q _ j a).symm⟩

theorem word844 (h : d.Inputs K) (xc : E x d.C)
    (fs : fn (el i) (el d.b) s) (sx : sub s x) (yc : E y d.C) :
    sub s y ↔ IU844.PrefixEq x y i :=
  (prefixAgrees h xc fs sx yc).trans (pref844 _ _ _).symm

theorem open844 (h : d.Inputs K) (op : IU844.OpenSet d.w d.C A) : d.bor A := by
  apply (bor822 h _).mp
  apply IU822Internal.DiagProb.openCantor.borel (zf822 h.zf)
  refine ⟨(subset822 h A).mpr op.1,?_⟩
  intro x xa
  obtain ⟨i,ni,nb⟩ := op.2 _ ((memDef _ _).mp xa)
  exact ⟨i,(nat822 h.zf _).mpr ni,fun y yc e =>
    (memDef _ _).mpr (nb _ ((binary822 h y).mp yc) ((pref844 _ _ _).mpr e))⟩

theorem cylOpen844 (h : d.Inputs K) (ni : d.N i) (fs : fn (el i) (el d.b) s)
    (ca : d.cyl s A) : IU844.OpenSet d.w d.C A := by
  refine ⟨fun _ e => ((ca _).mp e).1,?_⟩
  intro x xa
  obtain ⟨xc,sx⟩ := (ca _).mp xa
  exact ⟨i,ni,fun y yc e => (ca y).mpr ⟨yc,(word844 h xc fs sx yc).mpr e⟩⟩

theorem contains844 (h : d.Inputs K) (sg : IU844.SigmaAlgebra d.w d.C D)
    (contains : ∀ A, IU844.OpenSet d.w d.C A → E A D) : d.sigma D := by
  refine ⟨sg.2.1,?_,?_,?_⟩
  · rintro s ⟨n,nn,fs⟩
    have : Nonempty M := ⟨d.z⟩
    obtain ⟨a,ca⟩ := (zf842 h.zf).sep d.C (IU842.sub s) (by fm)
    exact ⟨a,contains a (cylOpen844 h nn fs ca),ca⟩
  · intro A a
    obtain ⟨B,diff,b⟩ := sg.2.2.1 A a
    exact ⟨B,b,diff⟩
  · intro f ff
    obtain ⟨U,un,ud⟩ := sg.2.2.2 _ (maps844.mpr ff)
    exact ⟨U,ud,(toUn ff).mp un⟩

theorem borel844 (h : d.Inputs K) (dom : ∀ x, E x D ↔ d.bor x) :
    IU844.Borel d.w d.C D := by
  have F := (nativeBor h).2
  refine ⟨⟨(dom _).mpr F.full,fun _ e => ((dom _).mp e).1,?_,?_⟩,
    fun _ op => (dom _).mpr (open844 h op),
    fun _ sg contain _ e => ((dom _).mp e).2 _ (contains844 h sg contain)⟩
  · intro A ad
    obtain ⟨B,b,diff⟩ := F.compl _ ((dom _).mp ad)
    exact ⟨B,diff,(dom _).mpr b⟩
  · intro f ff
    have bf : fn d.N d.bor f := widen (maps844.mp ff) (fun i e => (dom i).mp e)
    obtain ⟨B,b,un⟩ := F.unions _ (fn842.mpr bf)
    exact ⟨B,un,(dom _).mpr b⟩

theorem borelDom844 (h : d.Inputs K) (bor : IU844.Borel d.w d.C D) :
    ∀ x, E x D ↔ d.bor x := by
  obtain ⟨A,ea⟩ := (nativeBor h).1
  have b := borel844 h ea
  intro x
  exact ⟨fun xd => (ea _).mp (bor.2.2 _ b.1 b.2.1 x xd),
    fun bx => b.2.2 _ bor.1 bor.2.1 x ((ea _).mpr bx)⟩
end
end IU841.Link
