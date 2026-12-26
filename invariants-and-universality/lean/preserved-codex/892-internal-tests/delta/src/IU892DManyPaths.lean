import IU892DBinPaths
import IU892DThinFibers

/-! The usable tree cannot have a bounded number of paths.
Within the given cylinder, discard meager nodes and the fibers
of the current internal finite list, then extend that list. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests
universe u
variable {M : Type u} [L.Structure M]

namespace Growth
open Paste
variable {w c r f g h q i j k m n x y z a b s t u v o d mu G F W U H T : M}


theorem paths (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hd : ProductOf d H c) (ht : MapTo t d c) (hx : x ∈ₘ H)
    (thin : Thin t x c w) (hs : Word s w) (hU : Cylinder U s c) (hm : m ∈ₘ w) :
    ∃ f, Paths f m t x U c w := by
  obtain ⟨a,ha,hpath⟩ := avoid_bad_bins Z hw ad hc t x U
  refine hw.induct Z (fun e => ∃ f, Paths f (e arg) (e (param t)) (e (param x))
    (e (param U)) (e (param c)) (e (param w))) (by apply D.ex; apply D.Paths) ?_ ?_ m hm
  · intro z hz
    have he {i r : M} (h : Get z i r) : False := hz i ((hz.map c).1.domain h)
    exact ⟨z,hz.map c,fun _ _ _ h => (he h).elim,fun _ _ h => (he h).elim⟩
  · rintro n j hn hj ⟨f,hf,hinj,hgood⟩
    change MapTo f n c at hf
    obtain ⟨b,hb,hcov⟩ := avoid_fibers Z hw ad hc thin hn hf
    obtain ⟨e,he⟩ := Z.join a b
    obtain ⟨y,hy,hsy,hny⟩ := cantor_baire_ZF Z hw hc hs (join_meager Z ha hb he)
    obtain ⟨p,hp⟩ := Z.op x y
    obtain ⟨r,hr⟩ := ht.total (hd.get hx hy hp)
    have hxy : HasBoth t x y r := ⟨p,hp,hr⟩
    have fresh (i : M) (h : Get f i r) : False :=
      hny ((he y).mpr (.inr (hcov i r y h hy hxy)))
    have hpr := hpath y r ((hU y).mpr ⟨hy,hsy⟩) (fun h => hny ((he y).mpr (.inl h))) hxy
    obtain ⟨g,hg⟩ := Pairing.extend Z f n r
    have read {i u : M} (h : Get g i u) : Get f i u ∨ i = n ∧ u = r := by
      obtain ⟨v,hv,hmv⟩ := h
      exact ((hg v).mp hmv).imp (fun k => ⟨v,hv,k⟩) (fun k => hv.inj k)
    refine ⟨g,Pairing.extend_map Z hf (ht.range hr) hj hg,?_,?_⟩
    · intro i l v hi hl
      rcases read hi with h|⟨ei,ev⟩ <;> rcases read hl with k|⟨el,e⟩
      · exact hinj i l v h k
      · exact (fresh i (e ▸ h)).elim
      · exact (fresh l (ev ▸ k)).elim
      · exact ei.trans el.symm
    · intro i u h
      rcases read h with h'|⟨_,eq⟩
      · exact hgood i u h'
      · subst u
        exact hpr

#check paths
#print axioms paths
end Growth
end IU.SmallTests
