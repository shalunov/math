import IU823Machine
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}
variable {o t : Fn M} {F W : M.obj} {n : N M}

def Attained (o : Fn M) (W : M.obj) := ∃ F n, Runs o F n ∧ Past M F n W

theorem attained_empty (o : Fn M) : Attained o M.empty :=
  ⟨M.empty,0,fun _ h => (lt0 _ h).elim,fun _ =>
   ⟨fun h => (M.empty_spec _ h).elim,fun ⟨i,h,_⟩ => (lt0 i h).elim⟩⟩
theorem Attained.combine {U : M.obj} (u : Attained o W) (v : Attained o U) :
    ∃ T, Attained o T ∧ M.sub W T ∧ M.sub U T := by
  obtain ⟨f,n,hf,hw⟩ := u
  obtain ⟨g,m,hg,hu⟩ := v
  obtain ⟨h,T,p,q,r⟩ := merge hf hg hw hu
  exact ⟨T,⟨h,_,p,q⟩,r⟩

theorem append_row (u : Attained o W) (ht : Inside t) (h : Instruction o W t) :
    Proved o t := by
  obtain ⟨F,n,hf,hw⟩ := u
  obtain ⟨z,g⟩ := ht
  obtain ⟨H,d⟩ := seq_exists M (f:=fun i => if i < n then read M F i.v else z)
    (by apply V.ite <;> fd)
  have l (i) (hi : i < n) : read M F i.v = read M H i.v := by rw [d,ite_eq_left hi]
  have e : read M H n.v = z := by rw [d,ite_eq_right (ir n)]
  obtain ⟨T,ht'⟩ := past_exists M H (S n)
  refine ⟨H,S n,T,?_,ht',z,(ht' z).mpr ⟨n,next n,e.symm⟩,g⟩
  intro i hi
  rcases ltS.mp hi with rfl|h'
  · dsimp only
    rw [e,g.fun_eq]
    refine ⟨g,W,fun x => (hw x).trans ?_,h⟩
    exact exists_congr fun j => and_congr_right fun hj => by rw [l j hj]
  · obtain ⟨R,w⟩ := past_exists M H i
    exact row hf h' w (l i h') (fun j hj => ⟨_,hj,l _ (trans hj h')⟩)

theorem graph_bound {z : M.obj} (g : Graph t z) :
    M.mem z (M.power (M.power (M.power M.omega))) := by
  apply (M.power_spec _ _).mpr
  intro u hu
  obtain ⟨i,rfl⟩ := (g u).mp hu
  apply (M.power_spec _ _).mpr
  intro x hx
  rcases (M.pair_spec _ _ _).mp hx with rfl|rfl <;>
    apply (M.power_spec _ _).mpr <;> intro y hy <;>
    rcases (M.pair_spec _ _ _).mp hy with rfl|rfl <;> exact N.ok _

theorem program_bank (ho : Inside o) :
    ∃ W, ∀ t, Table W t ↔ Proved o t := by
  obtain ⟨W,h⟩ := sep (M.power (M.power (M.power M.omega)))
    (p:=fun z => Proved o (val M z)) (D.proved ho (FnV.rd (V.root _)))
  refine ⟨W,fun t => ⟨?_,?_⟩⟩
  · rintro ⟨z,hz,g⟩
    exact g.fun_eq ▸ ((h z).mp hz).2
  · intro p
    have keep := p
    obtain ⟨_,_,_,_,_,z,_,g⟩ := p
    exact ⟨z,(h _).mpr ⟨graph_bound g,by rwa [g.fun_eq]⟩,g⟩

theorem program_closed (o : Fn M) {W : M.obj} (p : ∀ t, Table W t ↔ Proved o t) :
    Closed o W := by
  have k (t) (e : Table W t) : ∃ T, Attained o T ∧ Table T t := by
    obtain ⟨F,n,U,r,s,l⟩ := (p t).mp e
    exact ⟨U,⟨F,n,r,s⟩,l⟩
  intro t ht e
  apply (p t).mpr
  rcases e with rfl|rfl|h|⟨f,hf,r⟩|⟨f,g,hf,hg,r⟩|⟨f,g,l,hf,hg,hl,r⟩
  · exact append_row (attained_empty _) ht (.inl rfl)
  · exact append_row (attained_empty _) ht (.inr (.inl rfl))
  · exact append_row (attained_empty _) ht (.inr (.inr (.inl h)))
  · obtain ⟨T,u,v⟩ := k f hf
    exact append_row u ht (.inr (.inr (.inr (.inl ⟨f,v,r⟩))))
  · obtain ⟨T,u,v⟩ := k f hf
    obtain ⟨U,w,z⟩ := k g hg
    obtain ⟨_,a,b,c⟩ := u.combine w
    exact append_row a ht (.inr (.inr (.inr (.inr (.inl ⟨f,g,v.mono b,z.mono c,r⟩)))))
  · obtain ⟨T,u,v⟩ := k f hf
    obtain ⟨U,w,z⟩ := k g hg
    obtain ⟨V,j,y⟩ := k l hl
    obtain ⟨_,a,b,c⟩ := u.combine w
    obtain ⟨_,a',b',c'⟩ := a.combine j
    exact append_row a' ht (.inr (.inr (.inr (.inr (.inr
      ⟨f,g,l,(v.mono b).mono b',(z.mono c).mono b',y.mono c',r⟩)))))

theorem sound (h : Runs o F n) {W : M.obj} (w : Closed o W) :
    ∀ i : N M, i < n → M.mem (read M F i.v) W := by
  suffices ∀ k : N M, ∀ i : N M, i < k → i < n → M.mem (read M F i.v) W from
    fun i e => this n i e e
  intro k
  apply D.ind (r:=fun k => ∀ i : N M, i < k → i < n → M.mem (read M F i.v) W)
    _ (fun i hi => (lt0 _ hi).elim) _ k
  · fg
  intro j ih i hi hn
  rcases ltS.mp hi with e|e
  · subst i
    obtain ⟨g,Y,hy,m⟩ := h j hn
    have l : M.sub Y W := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := (hy x).mp hx
      exact ih u hu (trans hu hn)
    obtain ⟨z,hz,hg⟩ := w _ ⟨_,g⟩ (m.mono l)
    exact hg.eq g ▸ hz
  · exact ih i e hn

theorem finite_execution (ho : Inside o) : Computes o t ↔ Proved o t := by
  constructor
  · intro h
    obtain ⟨W,p⟩ := program_bank ho
    exact (p t).mp (h.2 W (program_closed o p))
  · rintro ⟨F,n,U,r,y,z,hz,g⟩
    obtain ⟨i,hi,rfl⟩ := (y z).mp hz
    exact ⟨⟨_,g⟩,fun W w => ⟨_,sound r w i hi,g⟩⟩
end IU823FO
