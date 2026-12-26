import IU845History
namespace IU845.Join
universe u
variable {M : Type u} [L.Structure M]
variable {z w C c f g o Y q μ τ ρ n r p a b d x y v A B D' E' h i j k s t X F : M}
set_option maxRecDepth 6200
set_option maxHeartbeats 3500000
attribute [local instance] same
variable {β : Base M} {l m u' : Fr β}

/-- Reconstruct the donor's full-history strategy inside the same model,
including a value off the player's turn and at inconsistent histories. -/
theorem sameAD (Z : ZF M) (hw : Omega w) (ad : AD w) : IU844.AD w := by
  intro A typed
  obtain ⟨a,b,clk⟩ := clocks Z hw
  obtain ⟨B,tb,e⟩ := clk.payoff Z typed
  rcases ad B tb with ⟨σ,st,win⟩|⟨σ,st,win⟩
  · have early : Earlier a b True := fun n i j k ni jk h =>
      clk.before n i j k ni jk (h.resolve_right fun bad => bad.1 trivial)
    obtain ⟨s,ms,follow⟩ := reconstruct Z hw clk.left clk.right clk.ainj early st
      (fun n i ni => iff_of_true (clk.even n i ni) trivial)
    refine .inl ⟨s,ms,?_⟩
    intro p mp h
    have pp := maps.mpr mp
    obtain ⟨x,mx,cx⟩ := column Z clk.left pp
    obtain ⟨y,my,cy⟩ := column Z clk.right pp
    exact iff_of_true ((e p x y pp mx my cx cy).mp
      (win y x (follow p x y pp mx my cx cy h))) trivial
  · have early : Earlier b a False := fun n i j k ni jk h =>
      clk.through n i j k ni jk (h.imp_right And.right)
    obtain ⟨s,ms,follow⟩ := reconstruct Z hw clk.right clk.left clk.binj early st
      (fun n i ni => iff_of_false (clk.odd n i ni) id)
    refine .inr ⟨s,ms,?_⟩
    intro p mp h
    have pp := maps.mpr mp
    obtain ⟨x,mx,cx⟩ := column Z clk.left pp
    obtain ⟨y,my,cy⟩ := column Z clk.right pp
    exact iff_of_false (fun pa => win x y (follow p y x pp my mx cy cx h)
      ((e p x y pp mx my cx cy).mpr pa)) id
end IU845.Join
