import ConstantEmbedding1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable (G J E : GroupCode M) {Q R S A d σ w f g : M.obj}

theorem LinearCopy.comp {ρ τ h k' b e : M.obj}
    (act : Action J R ρ) (v : LinearCopy J G R ρ σ d b h) (a : LinearCopy G E R σ τ b e k') :
    ∃ i, LinearCopy J E R ρ τ d e i := by
  have l := v.embedding.1
  have r := a.embedding.1
  obtain ⟨i,m,t⟩ := post l.1 r.1
  refine ⟨i,⟨⟨m,?_,?_⟩,?_⟩,?_,?_⟩
  · rw [t _ J.unit_mem,l.2.1,r.2.1]
  · intro x y hx hy
    rw [t _ (product_mem J hx hy),t _ hx,t _ hy,l.2.2 _ _ hx hy,
      r.2.2 _ _ (l.1.2 _ hx).1 (l.1.2 _ hy).1]
  · intro x y hx hy e
    rw [t _ hx,t _ hy] at e
    exact v.embedding.2 _ _ hx hy (a.embedding.2 _ _ (l.1.2 _ hx).1 (l.1.2 _ hy).1 e)
  · intro c x hc hx
    rw [t _ (act.mem J hc hx),t _ hx,v.scalar _ _ hc hx,a.scalar _ _ hc (l.1.2 _ hx).1]
  · intro x hx
    rw [t _ hx,a.length _ (l.1.2 _ hx).1,v.length _ hx]

/-- A complete extension using all internally bounded omega-rows.
    The size estimate is the actual ground-model countable power bound. -/
theorem complete_lengths (gch : M.GCH) (size : M.AtMost G.carrier M.K)
    (src : NormSpace G Q R f g w σ d) (defi : Definite G Q d) :
    ∃ E : GroupCode M, ∃ θ e t z, M.AtMost E.carrier M.K ∧ NormSpace E Q R f g w θ e ∧
      Definite E Q e ∧ CutComplete E e ∧ LocalNorm E Q R f e t z ∧ WeightLE E t M.K ∧
      ∃ i, LinearCopy G E R σ θ d e i := by
  obtain ⟨U,u⟩ := free_omega M
  have h := src.bounds G
  obtain ⟨D,p,a,full⟩ := all_bounded G h u.ultra
  have card : M.AtMost D.carrier M.K :=
    sequence_mono (M.ground_sequences gch) size p.map
  have ab := p.abelian G D src.abelian
  obtain ⟨b,b'⟩ := cut_distance G src.norm
  obtain ⟨l,v⟩ := limit_graph h.add.1 h.line u.ultra h.norm p.map
    (fun _ k => ((full _).mp k).2)
  have n := limit_norm G D p u.ultra v src.norm
  obtain ⟨r,m⟩ := cut_distance D n
  obtain ⟨E,j,s⟩ := separated_group D (m.pre D n ab)
  obtain ⟨e,k,sep,q⟩ := quotient_length D E n m ab s
  obtain ⟨t,z,loc⟩ := local_norm E n m s k q ab
  obtain ⟨y,tests⟩ := cut_distance E k
  have step : SequentialPower G D E Q R f d U l b r j e y :=
    ⟨src.norm,b',u,p,full,v,s,k,q,tests⟩
  obtain ⟨τ,g'⟩ := scalar_graph G D p h.scale a
  have h' := g'.laws G D p src.coeff src.laws
  have o := scale_bound G D p g' u.ultra v h
  obtain ⟨θ,t'⟩ := push_action D E o n m g'.1 (h'.respects D g'.1) h.times s
  have sz := ZFCModel.trans (sub_bound s.reps.sub) card
  have scale := t'.scale D E g'.1 (limit_scale G D p g' u.ultra v h n h') s q
  have comm := s.abelian D E ab
  exact ⟨E,θ,e,t,z,sz,⟨src.coeff,comm,k,t'.1,t'.laws D E g'.1 s src.coeff h',scale⟩,
    sep,step.complete G D E comm,loc,weight_small E M.laws.K_spec.1 loc.2.1 sz,
    step.embedding G D E h.scale g' t' defi⟩

end IU1796.History
