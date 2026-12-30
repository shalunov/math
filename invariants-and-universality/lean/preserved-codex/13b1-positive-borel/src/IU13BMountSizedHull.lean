import IU13BMountWitnessSize
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

/-- Choose the internal and ambient selectors together before forming the
marked shell. Its size certificate belongs to the same P as the rank cut A. -/
theorem sized_hull (p : Stocked M P) (ap : M.mem A P) (bp : M.mem B P)
    (x : Stocked M X) (rc : RegularCut M X α H B) (wa : M.mem M.omega α)
    (ba : M.sub B A) (aa : M.mem α A) (fa : M.mem F A)
    (ep : M.mem e P) (m : M.Map e α B) (o : M.Onto e α B)
    (a : Local M A) (bounds : Bounds M A) (lists : HasLists M A A) :
    ∃ U Y j, Built M A B α F U Y j ∧ M.mem U P ∧
      ∃ f, M.mem f P ∧ M.Map f α U ∧ M.Onto f α U := by
  obtain ⟨C,J,c⟩ := Calculus.choose_together p.toLocal ap
  obtain ⟨W,mw⟩ := M.cartesian M.omega A
  obtain ⟨R,k⟩ := sk_op_graph M A C W
  obtain ⟨U,h,bu,au,fu⟩ := marked_shell R ba aa fa
  have sz := Calculus.shell_size p.toLocal p.bounds ap bp x rc wa ba aa fa ep m o c mw k h
  have tv := h.witnesses mw c.choice k
  obtain ⟨Y,j,ty,el,r⟩ := tv.anticollapse h.below a.trans
  have bt := rc.hist.transitive (at_top _ _) rc.top
  have bs := source_below rc x.toFragment wa x.countable
  obtain ⟨s,b,l,fix⟩ := h.collapse_stock lists el r ty a bounds bt (rc.ordinals _ wa) bs
    (fun _ z => (M.adjoin_iff _ _ _).mpr (.inl ((M.adjoin_iff _ _ _).mpr (.inl z))))
  have inc : M.sub B (M.adjoin B α) := fun _ t => (M.adjoin_iff _ _ _).mpr (.inl t)
  have tr : M.isTrans (M.adjoin B α) := by
    intro t v i q
    rcases (M.adjoin_iff _ _ _).mp v with z|rfl
    · exact inc _ (bt _ z _ q)
    exact inc _ (rc.ordinals _ q)
  obtain ⟨low,fixed⟩ := anticollapse el ty tr (fun t v =>
    (r _).mp (h.closed.1 _ ((M.adjoin_iff _ _ _).mpr (.inl v))))
  have mark : M.mem α (M.adjoin B α) := (M.adjoin_iff _ _ _).mpr (.inr rfl)
  obtain ⟨D,mc⟩ := c.graph
  exact ⟨U,Y,j,⟨⟨C,D,W,R,mc,c.choice,mw,k,h⟩,tv,r,el,s,b,l,
    fun _ t => low _ (inc _ t),fix,⟨low _ mark,fixed _ mark⟩,fu⟩,sz⟩
end IU13B1.Neeman
