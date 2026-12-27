import ExtendTable1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J L Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}

variable {I : Type u} [Nontrivial I] {X : I → Type u} {v : View M X κ}
variable {n S₀ F₀ f g a b i j : S.{u}} {k : ℕ} {p : Fin k ≃ I}
variable {N₀ : Clock (segment M ℵ₀)} {code : ResultCode M V κ Rl}
  {ord W r Z τ T table F h : S.{u}}
  {D₀ : DomainsOn V (segment M ℵ₀) (segment M θ) (segment M κ)}

theorem pullback (c : Frame V m) (down : ∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀))
    (e : n.Equiv (N₀.tick k)) (hh : h ∈ V) (d : DomainsIn V θ v) (hr : v.reals = Rl)
    (sl : Slice V n (segment M θ) S₀ F₀) (sq : Square V M X n (segment M θ) S₀ F₀ N₀ p f g)
    (ag : BankAgreement H code N₀ (orderKeys M p) n (axisSet M I) ord J v.args v.rules W r Z τ)
    (read : ∀ z ∈ axisSet M (sites X), ∀ x, pairSet z x ∈ f → ∀ y ∈ Rl,
      pairSet x y ∈ T ↔ pairSet z y ∈ table)
    (hf : F ∈ V) (fn : SetFunction F₀ (segment M κ) F)
    (run : Runs H code N₀ n (segment M θ) S₀ F₀ h T F) :
    ∃ G₀ ∈ V, SetFunction (axisSet M (TaggedFace X)) (segment M κ) G₀ ∧
      H.spells code (orderKeys M p) v h table G₀ := by
  obtain ⟨G₀,hG,funG,app⟩ := chain c d.faces sl.faces code.kappa sq.faceIn sq.face.1 hf fn
  refine ⟨G₀,hG,funG,fun x => ?_⟩
  obtain ⟨u,hu,xu⟩ := (sq.site.1.2 _ (pointMem d x)).1
  obtain ⟨a,ha,fa,y,hy,ty,linked,out⟩ := run _ hu
  have az := (ag.args.targetSpec _ ha).mpr fa
  obtain ⟨t,ht,ta⟩ := ag.args.bij.2 _ az
  refine ⟨t,ht,y,hr.symm ▸ hy,(read _ (pointMem d x) _ xu _ hy).mp ty,?_,
    (acrossOutput c down e hh ag ht az ta).mp out⟩
  intro i
  obtain ⟨l,hl,u,b,hb,z,w⟩ := linked _ (posIn p e i)
  have edge : pairSet (pos N₀ p i) (key M i) ∈ ord := by
    simpa only [pos,Equiv.apply_symm_apply] using ag.positions.atKey (p.symm i)
  exact ⟨b,hb,app _ _ _ ((sq.square x _ xu i l hl).mpr u) z,
    (ag.labels _ ht _ az ta _ _ edge b).mpr w⟩

theorem canonical_missed_table_at (c : Frame V m)
    (down : ∀ n ∈ segment M ℵ₀, Normalize.sub n (segment M ℵ₀))
    (e : n.Equiv (N₀.tick k)) (hj : J ∈ V) (d : DomainsIn V θ v) (hr : v.reals = Rl)
    (sl : Slice V n (segment M θ) S₀ F₀) (sq : Square V M X n (segment M θ) S₀ F₀ N₀ p f g)
    (ag : BankAgreement H code N₀ (orderKeys M p) n (axisSet M I) ord J v.args v.rules W r Z τ)
    (miss : H.Miss code (orderKeys M p) v J W table) :
    ∃ T ∈ V, Missed H code N₀ n (segment M θ) S₀ F₀ J T ∧
      ∃ y ∈ Rl, Graph S₀ Rl T (Padded (axisSet M (sites X)) f table y) := by
  have fn := miss.graph.2
  rw [hr] at fn
  obtain ⟨zero,hz,empty⟩ := separate c code.omega (fun z => ¬z.Equiv z)
    ((var c).eq (var c)).neg
  have hy := (code.full _ hz).mpr (PSet.subset_iff.mpr fun _ h => ((empty _).mp h).1)
  obtain ⟨T,hT,graph,read⟩ := extendTable c d.sites sl.sites code.reals sq.siteIn sq.site
    miss.graph.1 fn hy
  refine ⟨T,hT,⟨graph.1,?_⟩,_,hy,graph⟩
  rintro ⟨h,hh,F,hf,u,run⟩
  obtain ⟨G₀,hG,funG,sp⟩ := pullback c down e (c.down hj hh) d hr sl sq ag read hf u run
  exact miss.blocked _ hh G₀ hG funG sp

end IU1795.Ordinary.Transport
end
