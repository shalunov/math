module

public import RootPackageStatement

@[expose] public section
universe u
namespace IU.Root

theorem full_root_calculation : FullRootCalculation.{u} := by
  intro κ hSing S hInf hBelow hIndex hCof
  obtain ⟨J,e,hJ,s,hI,hUI,hAll⟩ :=
    uni_val_root_calculation κ hSing S hInf hBelow hIndex hCof
  let _ : Nonempty J := hJ
  refine ⟨J,e,packPositiveLength s,hI,hUI,hAll,?_,?_⟩
  · intro n X
    exact packUniform_subdivOf n s X
  · intro n hn X
    exact packUniform_even_geometry n s X hn

#print axioms full_root_calculation
end IU.Root
