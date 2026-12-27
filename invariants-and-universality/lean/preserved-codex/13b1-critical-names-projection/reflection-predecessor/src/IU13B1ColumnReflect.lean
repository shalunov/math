import IU13B1ColumnTable
import IU13B1Stations

/-! The §13.B.1 reflection step for four actual ground name maps.
Use one internal stationary set of cuts for the restrictions of the
arbitrary final relation and the final list of section codes. -/
namespace IU16410.ZFCModel.Columns13B1
open IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M E F : ZFCModel.{u}}
variable {a P L T O Q X Y K U X₀ Y₀ K₀ U₀ : M.obj} {G : M.obj → Prop}
variable {B A C x y k u : F.obj}

theorem join_at_cut (g : Inclusion M F) (ha : M.mem a M.omegaTwo)
    (all : together M X Y K U Q a G) (tab : Table g B A C x y k u)
    (inc : increasing g B) (codes : F.Map C (F.power F.omega) (F.power F.omega))
    (vx : evaluated g G X M.omegaTwo x) (vy : evaluated g G Y M.omegaTwo y)
    (vk : evaluated g G K M.omegaTwo k) (vu : evaluated g G U M.omegaTwo u)
    (e : Inclusion M E) (j : Inclusion E F) (same : ∀ z, j.j (e.j z) = g.j z)
    (H : E.obj) (trace : ∀ p, M.mem p Q → (E.mem (e.j p) H ↔ G p))
    (old : earlier g B a j) :
    ∃ R S, E.Rel (E.power E.omega) (E.power E.omega) R
      (fun v w => F.atPair A (j.j v) (j.j w)) ∧
      E.Map S (E.power E.omega) (E.power E.omega) ∧
      ∀ v, E.mem v (E.power E.omega) → j.j (E.app S v) = F.app C (j.j v) := by
  obtain ⟨X',hx⟩ := all.1 E e H trace
  obtain ⟨Y',hy⟩ := all.2.1 E e H trace
  obtain ⟨K',hk⟩ := all.2.2.1 E e H trace
  obtain ⟨U',hu⟩ := all.2.2.2 E e H trace
  have cx := compare g e j same hx vx ha
  have cy := compare g e j same hy vy ha
  have ck := compare g e j same hk vk ha
  have cu := compare g e j same hu vu ha
  have low := M.laws.omegaTwo_spec.1.1.1 _ ha
  have cov : covers E (e.j a) (e.j M.omegaOne) X' Y' := by
    intro v w hv hw
    obtain ⟨b,i,t,hb,hi,ht,p,q⟩ := together_earlier ha inc old v w hv hw
    obtain ⟨l,hl,r,s⟩ := tab.square b (low _ hb) i t hi ht
    exact ⟨_,_,(e.mem _ _).mpr hb,(e.mem _ _).mpr hl,
      j.inj _ _ ((cx b l hb hl).trans (r.trans p)),
      j.inj _ _ ((cy b l hb hl).trans (s.trans q))⟩
  obtain ⟨R,r⟩ := assemble_relation (d := E.empty) (A := A) j hx.1 hy.1 hu.1 cov (by
    intro b i hb hi
    obtain ⟨c,hc,rfl⟩ := (e.members _ _).mp hb
    obtain ⟨l,hl,rfl⟩ := (e.members _ _).mp hi
    rw [cx _ _ hc hl,cy _ _ hc hl,← j.mem,j.zero,cu _ _ hc hl]
    exact tab.truth _ _ ((g.mem _ _).mpr (low _ hc)) ((g.mem _ _).mpr hl))
  obtain ⟨S,s,t⟩ := assemble_codes j hx.1 hk.1 cov codes (by
    intro b i hb hi
    obtain ⟨c,hc,rfl⟩ := (e.members _ _).mp hb
    obtain ⟨l,hl,rfl⟩ := (e.members _ _).mp hi
    rw [cx _ _ hc hl,ck _ _ hc hl]
    exact tab.code _ _ ((g.mem _ _).mpr (low _ hc)) ((g.mem _ _).mpr hl))
  exact ⟨R,S,r,s,t⟩

/-- Choose the stationary set in the ground, before taking G, E or F.
The only time-of-appearance requirement at the cut is on individual reals,
not on the restriction of A or on the family of section codes. -/
theorem stationary_restrictions (it : Iteration M P L T O) (hc : Bank13B2.chain M P L)
    (mx : M.Map X M.omegaTwo X₀) (my : M.Map Y M.omegaTwo Y₀)
    (mk : M.Map K M.omegaTwo K₀) (mu : M.Map U M.omegaTwo U₀) :
    ∃ V S, M.Map V M.omegaTwo M.omegaTwo ∧ Stationary M S ∧
      (∀ a, M.mem a S ↔ M.mem a M.omegaTwo ∧ closedUnder M V a ∧ M.Cofinality M.omegaOne a) ∧
      ∀ a, M.mem a S → ∀ Q, Cut M P a Q → ∀ G, Meets M P L G →
        Meets M Q L (fun p => G p ∧ M.mem p Q) ∧
        ∀ (F : ZFCModel.{u}) (g : Inclusion M F) (B A C x y k u : F.obj),
          Table g B A C x y k u → increasing g B →
          F.Map C (F.power F.omega) (F.power F.omega) →
          evaluated g G X M.omegaTwo x → evaluated g G Y M.omegaTwo y →
          evaluated g G K M.omegaTwo k → evaluated g G U M.omegaTwo u →
        ∀ (E : ZFCModel.{u}) (e : Inclusion M E) (j : Inclusion E F),
          (∀ z, j.j (e.j z) = g.j z) →
        ∀ H, (∀ p, M.mem p Q → (E.mem (e.j p) H ↔ G p)) → earlier g B a j →
          ∃ R D, E.Rel (E.power E.omega) (E.power E.omega) R
            (fun v w => F.atPair A (j.j v) (j.j w)) ∧
            E.Map D (E.power E.omega) (E.power E.omega) ∧
            ∀ v, E.mem v (E.power E.omega) → j.j (E.app D v) = F.app C (j.j v) := by
  obtain ⟨V,v,z⟩ := simultaneous_closed it hc mx my mk mu
  obtain ⟨S,s,eq⟩ := cuts v
  refine ⟨V,S,v,s,eq,?_⟩
  intro a h Q q G hg
  obtain ⟨ha,cl,_⟩ := (eq _).mp h
  obtain ⟨m,d⟩ := z a Q ha cl q G hg
  exact ⟨m,fun _ g _ _ _ _ _ _ _ t i c vx vy vk vu _ =>
    join_at_cut g ha d t i c vx vy vk vu⟩

end IU16410.ZFCModel.Columns13B1
