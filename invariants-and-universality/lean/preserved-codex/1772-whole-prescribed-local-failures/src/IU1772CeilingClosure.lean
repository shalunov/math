import IU1772CeilingCollect
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d h l s Z I B₀ : ZFSet.{u}}
variable {P : InternalForcing M}
variable {S Z₀ Q Γ Ξ Ω Δ χ κ τ μ : ZFSet.{u}}


theorem below_insert (W : Space N) (om : O ∈ N) (o : Digits O)
    (idx : Indexed N s) (os : O ⊆ s) (um : U ∈ N)
    (b : Below N U s) (am : a ∈ N) : Below N (insert a U) s := by
  obtain ⟨dm,l⟩ := room W om o idx.1 os
  obtain ⟨f,fm,fn,k⟩ := compose_injections W um idx.1 dm b l
  let R := insert (pair a ∅) f
  have m : R ∈ N := insert_mem W (W.pairing am (W.down om (o.mem 0))) fm
  have e (x y) : pair x y ∈ R ↔ (x = a ∧ y = ∅) ∨ pair x y ∈ f := by
    simp only [R,mem_insert_iff,pair_inj]
  refine thin_relation W (insert_mem W am um) idx m ?_ ?_
  · intro x h
    rcases mem_insert_iff.mp h with rfl|p
    · exact ⟨∅,os (o.mem 0),(e _ _).mpr (.inl ⟨rfl,rfl⟩)⟩
    obtain ⟨y,yf,_⟩ := fn.2 _ p
    exact ⟨y,(mem_sdiff.mp (pair_mem_prod.mp (fn.1 yf)).2).1,(e _ _).mpr (.inr yf)⟩
  intro x y z u v
  have nz {x} (h : pair x z ∈ f) (r : z = ∅) : False :=
    (mem_sdiff.mp (pair_mem_prod.mp (fn.1 h)).2).2 (mem_singleton.mpr r)
  rcases (e _ _).mp u with p|p <;> rcases (e _ _).mp v with q|q
  · exact p.1.trans q.1.symm
  · exact (nz q p.2).elim
  · exact (nz p q.2).elim
  exact k _ _ _ p q

theorem indexed_below (W : Space N) (idx : Indexed N s) (am : a ∈ N)
    (b : Below N a s) : Indexed N a := by
  obtain ⟨sm,x,xm,i,k⟩ := idx
  exact ⟨am,x,xm,i,compose_injections W am sm xm b k⟩

def ClosedShort (N χ : ZFSet.{u}) :=
  ∀ a ∈ N, a ⊆ sectionH N χ → SmallIn N χ a → a ∈ sectionH N χ

theorem short_closure (B : GroundZF M) {G : Set P.Conditions} (gen : Generic P G)
    (cm : χ ∈ extension P G) (ord : OrdinalSet χ) (sc : s ∈ χ)
    (om : O ∈ extension P G) (o : Digits O) (os : O ⊆ s)
    (i : Indexed (extension P G) s) (sq : Below (extension P G) (prod s s) s)
    (low : ∀ b ∈ χ, Below (extension P G) b s)
    (p : Pow (extension P G) (prod s s) Y) (idx : Indexed (extension P G) (prod s Y)) :
    ClosedShort (extension P G) χ := by
  intro a am sub h
  have W := generic_space B gen
  obtain ⟨V,vm,t,av⟩ := cover B gen am
  have b := compressed W cm i.1 low am h
  have l := times W am i.1 i.1 i.1 b (identity_below W i.1 (fun _ k => k))
  have k := compose_injections W (W.prod am i.1) (W.prod i.1 i.1) i.1 l sq
  have ix := indexed_below W i (W.prod am i.1) k
  obtain ⟨F,fm,one,g⟩ := choose_views W cm i.1 low p idx am sub
  obtain ⟨U,um,tr,au,u⟩ := row_cover W i.1 (ord.sub sc) idx.1 fm vm t am (t _ av) one g ix
  have us := compose_injections W um ix.1 i.1 u k
  refine (section_iff W).mpr ⟨_,insert_mem W am um,?_,mem_insert _ _,s,sc,ord.sub sc,
    below_insert W om o i os um us am⟩
  intro x z y q
  apply mem_insert_of_mem
  exact (mem_insert_iff.mp z).elim (fun e => au (e ▸ q)) (fun m => tr _ m q)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Ceiling
end
