import IU8101PBorelCantelli
open IU16410 IU823FO IU8111 Classical
open IU862.Native.Arithmetic IU862.Native.Iteration IU862.Native.Iteration.Raw
open IU862.Native.Bridge
noncomputable section
namespace IU8101.FO.Probability
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 4200000
set_option maxRecDepth 6100

variable {X Dm C R μ ν θ τ E Z U : M.obj}

theorem eventual_quotient (_ad : AD M) (c : CBER M X Dm C R E) (z : Trials M X Dm E μ Z) :
    ∃ U G, M.sub U (Q M X E M.omega) ∧
      Event (piChart M X Dm M.omega) (pullQ M X E M.omega U) ∧ On M M.omega G ∧
      (∀ i : N M, read M G i.v = onward M X Z i) ∧ Joins M G (pullQ M X E M.omega U) := by
  let G := tab M M.omega fun x => onward M X Z (asN M x)
  have g := tab_spec M.omega (vOnward X Z (Num.norm (V.root M)))
  have d (i : N M) : read M G i.v = onward M X Z i := by unfold G;rw [g.2 _ i.ok,asN_v]
  obtain ⟨B,b,j⟩ := event_join (G:=G) (fun i => by rw [d];exact onward_event c.codes z i)
  have v : BlockInvariant M X E M.omega B := by
    intro x y hx hy h
    have a := (q_eq c.family (fun _ u => u) hx hy).mp h
    rw [j,j]
    apply exists_congr
    intro i
    rw [d,onward_spec,onward_spec,and_iff_right hx,and_iff_right hy]
    apply forall_congr'
    intro k
    exact imp_congr_right fun _ => (z.2 k).2.1 _ _ (((mem_part _ _ _ _).mp hx).2 _ k.ok)
      (((mem_part _ _ _ _).mp hy).2 _ k.ok) (a _ k.ok)
  obtain ⟨U,u,e⟩ := descend b v
  exact ⟨U,G,u,by rwa [e],g.1,d,by rwa [e]⟩

theorem singular_products (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (inf : ¬ ∃ h, EventuallyErgodic M X Dm E μ h) :
    ∃ Z θ τ U, Trials M X Dm E μ Z ∧ Supplied M X Dm θ ∧
      (∀ i : N M, read M θ i.v = changed M X μ Z i) ∧
      EquivalentRows M X Dm μ θ ∧ ProductLaw M X Dm θ M.omega τ ∧
      M.sub U (Q M X E M.omega) ∧ Event (piChart M X Dm M.omega) (pullQ M X E M.omega U) ∧
      (∀ x, M.mem x (Part M X M.omega) → (M.mem (q M X E M.omega x) U ↔
        ∃ n : N M, ∀ i : N M, n ≤ i → M.mem (read M x i.v) (read M Z i.v))) ∧
      read M ν (pullQ M X E M.omega U) = M.empty ∧ read M τ (pullQ M X E M.omega U) = CutOne M := by
  obtain ⟨Z,z⟩ := select_trials ad c s m
  obtain ⟨θ,t,e,r,w⟩ := changed_supply c.codes s z
  have l := product_law ad c.codes t (I:=M.omega) (fun _ h => h)
  obtain ⟨U,G,u,b,_,d,j⟩ := eventual_quotient ad c z
  refine ⟨Z,θ,_,U,z,t,w,e,l,u,b,?_,?_,?_⟩
  · intro x hx
    have y := j x
    rw [pullQ_spec,and_iff_right hx] at y
    exact y.trans (exists_congr fun i => by rw [d,onward_spec,and_iff_right hx])
  · exact null_cover (G:=G) ad c.codes s (fun _ h => h) m
      (fun i => by rw [d];exact onward_event c.codes z i)
      (fun i => by rw [d];exact old_null ad c.codes s m z inf i) b (fun x => (j x).mp)
  exact borel_cantelli ad c.codes t l z r b
    (fun n x h => (j x).mpr ⟨n,by rwa [d]⟩)

theorem transfer_cover (ad : AD M) (p : Codes M X Dm C R)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (t : Supplied M X Dm θ) (l : ProductLaw M X Dm θ M.omega τ)
    (r : EquivalentRows M X Dm μ θ)
    (b : Event (piChart M X Dm M.omega) (pullQ M X E M.omega U))
    (w : QuotientCovers M X Dm E ν U) : read M τ (pullQ M X E M.omega U) = M.empty := by
  obtain ⟨G,g,h⟩ := w
  let H := tab M M.omega fun i => pullQ M X E M.omega (read M G i)
  have d (i : N M) : read M H i.v = pullQ M X E M.omega (read M G i.v) :=
    (tab_spec _ (backV (q_internal X E M.omega) (Part M X M.omega) ((V.const G).rd (V.root M)))).2 _ i.ok
  have a (i : N M) : Event (piChart M X Dm M.omega) (read M H i.v) ∧
      read M τ (read M H i.v) = M.empty := by
    obtain ⟨_,n,W,_,e,f,j⟩ := g.2 i
    have y : read M H i.v = cylinder M X (initial M n.v) (pullQ M X E (initial M n.v) W) := by
      apply M.ext
      intro x
      rw [d,pullQ_spec]
      by_cases hx : M.mem x (Part M X M.omega)
      · rw [and_iff_right hx,j _ (q_mem hx),quotient_cylinder _ _ _ _ hx]
      exact iff_of_false (fun v => hx v.1) (fun v => hx ((cylinder_event (prefix_sub n) e).1 _ v))
    rw [y]
    exact ⟨cylinder_event (prefix_sub n) e,(finite_equivalence ad p s m t l r n e).mp f⟩
  apply null_cover (G:=H) ad p t (fun _ u => u) l (fun i => (a i).1) (fun i => (a i).2) b
  intro x hx
  obtain ⟨u,y⟩ := (pullQ_spec _ _ _ _ _).mp hx
  obtain ⟨i,k⟩ := h _ y
  exact ⟨i,by rw [d,pullQ_spec];exact ⟨u,k⟩⟩

theorem probability_detection_reverse (ad : AD M) (c : CBER M X Dm C R E)
    (s : Supplied M X Dm μ) (m : ProductLaw M X Dm μ M.omega ν)
    (d : NullDetection M X Dm E ν) : ∃ h, EventuallyErgodic M X Dm E μ h := by
  by_contra inf
  obtain ⟨_,_,_,U,_,t,_,e,l,u,b,_,v,w⟩ := singular_products ad c s m inf
  have empty : Event (piChart M X Dm M.omega) M.empty :=
    open_event (fun _ h => (M.empty_spec _ h).elim) (fun _ h => (M.empty_spec _ h).elim)
  have y := d U u ⟨b.1,_,_,b,empty,m.1.empty,v,fun _ _ => Iff.rfl⟩
  exact zero_cut_ne_one M ((transfer_cover ad c.codes s m t l e b y).symm.trans w)

end IU8101.FO.Probability
