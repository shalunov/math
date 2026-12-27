import IU891MixtureChoice

/-! One common Borel domain for the chosen rows. The graph on it is
an actual restriction of the given graph, with no altered outputs. -/
open IU.SmallTests IU.SmallTests.DMeasure IU.SmallTests.Paste
open IU892Transfer
open IU891.Timed.RandomBank (Reads readsD name_exhaustion)
noncomputable section
namespace IU891.Timed.Mixture
universe u v
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5500
variable {X : Type u} [L.Structure X] {α : Type v}
variable {w c μ ν J W f g a b h k s r y z A B F G x i d E U V t : X}

theorem qualified_rows (Z : ZF X) (hw : Omega w) (hm : Probability μ c w)
    (hW : ListsWords W w) (hf : MapTo f c c) (hF : Graph F w)
    (rows : ∀ i h, Get F i h → ∃ r, Named J W μ c w f U V i r h) :
    ∃ d g, FullOn μ d c w ∧ MapTo g d c ∧ ReadsWords g c w ∧
      ∀ x v, Get g x v → Get f x v := by
  have small (i h : X) (p : Get F i h) : NullBorel μ h c w := by
    obtain ⟨_,_,_,_,_,_,_,_,nh,_⟩ := rows i h p
    exact nh
  obtain ⟨E,un⟩ := Z.collect hF
  have ne := null_sequence Z hw hm hF small un
  obtain ⟨d,dc⟩ := Z.diff c E
  have bd := ne.1.diff dc
  have full : FullOn μ d c w := by
    refine ⟨bd,fun a da => ?_⟩
    have e : a = E := Z.ext fun x => (da x).trans ((reverse_diff ne.1.1 dc) x).symm
    exact e.symm ▸ ne
  obtain ⟨g,hg,agree⟩ := Z.makeMap d c (fun v => Get (v (par f)) (v fstV) (v sndV))
    (by apply D.Get) (by
      intro x xd
      obtain ⟨v,p⟩ := hf.total (bd.1 x xd)
      exact ⟨v,⟨hf.range p,p⟩,fun _ q => hf.single q.2 p⟩)
  change ∀ x v, Get g x v → Get f x v at agree
  refine ⟨d,g,full,hg,?_,agree⟩
  intro s a b hs cy pre
  obtain ⟨i,gi⟩ := (hW.2 s).mpr hs
  have iw := hW.1.domain gi
  obtain ⟨h,gh⟩ := hF.2.1 i iw
  obtain ⟨_,s',_,_,gi',_,_,_,_,o,_,bo,match_on⟩ := rows i h gh
  have eq := hW.1.2.2 i s' s gi' gi
  subst s'
  apply bd.relative_diff Z bo
  intro x
  have eval (xd : x ∈ₘ d) : x ∈ₘ b ↔ ¬ x ∈ₘ o := by
    obtain ⟨v,gv⟩ := hg.total xd
    have away : ¬ x ∈ₘ h := fun xh => ((dc x).mp xd).2 ((un x).mpr ⟨i,h,iw,gh,xh⟩)
    exact (pre.eval hg gv).trans ((cy v).trans ((and_iff_right (hg.range gv)).trans
      (match_on x v (agree x v gv) away)))
  exact ⟨fun xb => ⟨pre.sub hg.1 x xb,(eval (pre.sub hg.1 x xb)).mp xb⟩,
    fun t => (eval t.1).mpr t.2⟩

end IU891.Timed.Mixture
