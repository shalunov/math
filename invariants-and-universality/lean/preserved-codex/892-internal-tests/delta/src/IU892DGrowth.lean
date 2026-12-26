import IU892DManyPaths
import IU892DSeparate
import IU892DColors

/-! The number of usable bins grows beyond every internal natural.
An injection is produced at each subsequent level. The domain of the
function, the point in that domain and the cylinder are all unchanged. -/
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


theorem usable_growth (Z : ZF M) (hw : Omega w) (ad : AD w) (hc : CantorSpace c w)
    (hd : ProductOf d H c) (ht : MapTo t d c) (hx : x ∈ₘ H)
    (thin : Thin t x c w) (hs : Word s w) (hU : Cylinder U s c) (hm : m ∈ₘ w) :
    ∃ n, n ∈ₘ w ∧ ∀ k, k ∈ₘ w → n ∈ₘ k → ∀ b T, Binary b → PowerOf T k b →
      ∃ g, MapTo g m T ∧ InjectiveOn g ∧ ∀ i v, Get g i v → Usable t x U v c w := by
  obtain ⟨f,hf,hinj,hgood⟩ := paths Z hw ad hc hd ht hx thin hs hU hm
  obtain ⟨n,hn,hsep⟩ := separate Z hw hc hm hf hinj
  refine ⟨n,hn,?_⟩
  intro k hk hnk b T hb hT
  obtain ⟨b',hb',hc'⟩ := hc
  have eq := BaireCat.same_binary Z hb' hb
  subst b'
  obtain ⟨g,hg,he⟩ := Z.makeMap m T (fun e => ∃ r, Get (e (par f)) (e fstV) r ∧ Sub (e sndV) r)
    (by apply D.ex; apply D.conj; apply D.Get; apply D.sub) (by
      intro i hi
      obtain ⟨r,hr⟩ := hf.total hi
      obtain ⟨v,hv,huni⟩ := DMeasure.palette_unique Z hw hc' hk hT (hf.range hr)
      refine ⟨v,⟨hv.1,r,hr,hv.2⟩,?_⟩
      rintro u ⟨hu,r',hr',hur'⟩
      have eq := hf.single hr' hr
      subst r'
      exact huni _ ⟨hu,hur'⟩)
  change ∀ i v, Get g i v → ∃ r, Get f i r ∧ Sub v r at he
  refine ⟨g,hg,?_,?_⟩
  · intro i j v hi hj
    obtain ⟨r,hr,hvr⟩ := he _ _ hi
    obtain ⟨u,hu,hvu⟩ := he _ _ hj
    exact hsep k hk hnk i j r u v hr hu ((hT v).mp (hg.range hi)).1 hvr hvu
  · intro i v hi
    obtain ⟨r,hr,hvr⟩ := he _ _ hi
    exact hgood i r hr v ⟨b,k,hb,hk,(hT v).mp (hg.range hi)⟩ hvr

#check usable_growth
#print axioms usable_growth
end Growth
end IU.SmallTests
