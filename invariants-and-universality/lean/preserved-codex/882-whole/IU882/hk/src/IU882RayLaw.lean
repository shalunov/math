import IU882RaySync
open IU823FO IU16410 IU882 Classical
noncomputable section
namespace IU882.Ray
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1800000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ} {a b c d : Γ → N M}
variable {o x y z w : Fn M}



theorem game (G : M.obj) :
    ∃ W, (∀ z, M.mem z W → ∃ p q, pairPlay (M:=M) p q z) ∧
    ∀ p q : Fn M, Inside p → Inside q →
      ((∃ z, pairPlay p q z ∧ M.mem z W) ↔ ¬ M.mem (result p q) G) := by
  let B := M.power (M.power (M.power M.omega))
  let P := fun z => ∃ f g, z = M.ordered f g ∧ Graph (val M f) f ∧
    Graph (val M g) g ∧ ¬ M.mem (result (val M f) (val M g)) G
  have d : D (base M) P := by
    unfold P
    repeat' first | with_reducible apply dResult | fo882
  obtain ⟨W,e⟩ := sep (M.power (M.power B)) d
  refine ⟨W,fun z hz => ?_,fun p q hp hq => ⟨?_,?_⟩⟩
  · obtain ⟨f,g,eq,u,v,_⟩ := ((e _).mp hz).2
    exact ⟨_,_,f,g,u,v,eq⟩
  · rintro ⟨z,⟨u,v,a,b,rfl⟩,hz⟩
    obtain ⟨f,g,eq,_,_,l⟩ := ((e _).mp hz).2
    obtain ⟨rfl,rfl⟩ := op_inj (M:=M) eq
    rwa [a.fun_eq,b.fun_eq] at l
  · intro k
    obtain ⟨f,a⟩ := hp
    obtain ⟨g,b⟩ := hq
    refine ⟨_,⟨_,_,a,b,rfl⟩,(e _).mpr ⟨?_,f,g,rfl,by rwa [a.fun_eq],
      by rwa [b.fun_eq],by rwa [a.fun_eq,b.fun_eq]⟩⟩
    have u : M.mem f B := graph_bound a
    have v : M.mem g B := graph_bound b
    apply (M.power_spec _ _).mpr
    intro x hx
    rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
      apply (M.power_spec _ _).mpr <;> intro y hy <;>
      rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> assumption


def Can (M : Model.{u}) (A : M.obj) :=
  ∃ f, Inside f ∧ ∀ p q : Fn M, Inside p → Inside q → Follows False f p q → M.mem (result p q) A

theorem can_def (M : Model.{u}) : D (base M) (Can M) := by
  unfold Can Follows
  simp only [quant_strategy,quant_plays,ite_false]
  repeat' first | with_reducible apply dResult | fo7

theorem determined (h : AD M) (A : M.obj) :
    Can M A ∨ ∃ f : Fn M, Inside f ∧ ∀ v, Reach True f v → ¬ M.mem v A := by
  obtain ⟨W,a,b⟩ := game A
  rcases h W a with ⟨f,g,k⟩|⟨f,g,k⟩
  · right
    refine ⟨f,g,?_⟩
    rintro _ ⟨p,q,d,e,r,rfl⟩
    exact (b p q d e).mp ((k p q d e r).mpr trivial)
  · exact .inl ⟨f,g,fun p q d e r => byContradiction
      (fun ne => (k p q d e r).mp ((b p q d e).mpr ne))⟩

theorem complementary (h : AD M) (A : M.obj) : Can M A ∨ Can M (diff M (Q M) A) := by
  rcases determined h A with v | ⟨f,hf,a⟩
  · exact .inl v
  right
  rcases determined h (diff M (Q M) A) with v | ⟨g,hg,b⟩
  · exact v
  obtain ⟨u,q,r,t,_⟩ := sync True hf hg hg
  exact (b u t ((diff_spec _ _ _).mpr ⟨q,a _ r⟩)).elim

theorem three (A B C : M.obj) (a : Can M A) (b : Can M B) (c : Can M C) :
    ∃ v, M.mem v A ∧ M.mem v B ∧ M.mem v C := by
  obtain ⟨f,d,k⟩ := a
  obtain ⟨g,e,l⟩ := b
  obtain ⟨h,u,m⟩ := c
  obtain ⟨v,_,⟨p,q,i,j,r,t⟩,⟨p',q',i',j',r',t'⟩,⟨p'',q'',i'',j'',r'',t''⟩⟩ := sync False d e u
  exact ⟨v,t ▸ k _ _ i j r,t' ▸ l _ _ i' j' r',t'' ▸ m _ _ i'' j'' r''⟩

theorem law (ad : AD M) :
    ∃ V, Ultra M (Q M) V ∧ ∀ A, M.sub A (Q M) → (M.mem A V ↔ Can M A) := by
  apply makeUltra _ _ (can_def M)
  · exact ⟨fun _ => 0,(Computes.kon (o:=fun _ => 0) 0).1,fun _ _ _ _ _ => (q_spec _).mpr ⟨_,rfl⟩⟩
  · intro h; obtain ⟨v,t,_⟩ := three _ _ _ h h h; exact M.empty_spec _ t
  · intro A B C a b l
    rcases complementary ad C with c | c
    · exact c
    obtain ⟨v,u,w,t⟩ := three _ _ _ a b c
    exact (((diff_spec _ _ _).mp t).2 (l v u w)).elim
  · exact complementary ad
end IU882.Ray
