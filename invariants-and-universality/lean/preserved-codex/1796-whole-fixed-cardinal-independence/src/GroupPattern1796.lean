import MarkedRows1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {T U Z : M.obj}

theorem group_pattern (ranks : RankFamily M T)
    (bits : M.Map U M.omegaOne (M.power M.omega))
    (G : GroupCode M) {a : M.obj} (ha : M.mem a G.carrier) (ne : a ≠ G.id) :
    ∃ H : GroupCode M, ∃ t, Metrizable H t ∧ WeightLE H t M.K ∧
      (Abelian G → Abelian H) ∧ (∀ L, Satisfies G L → Satisfies H L) ∧ Pattern H t T U := by
  obtain ⟨P,p⟩ := M.cartesian M.K M.omega
  obtain ⟨W,w⟩ := M.cartesian M.omega P
  have l : Blocks M T U P W := ⟨ranks,bits,p,w⟩
  have b := M.laws.K_spec.1
  have c := omega_le b
  have s := prod_size b w c (prod_size b p (M.refl_bound _) c)
  obtain ⟨H,F,g⟩ := basis_group G ha s
  obtain ⟨t,h⟩ := open_rows M H.carrier T U
  have m := row_metrizable l g.toPowerAlgebra h
  obtain ⟨_,i⟩ := metrize H m
  refine ⟨H,t,m,weight_small H b i g.size,power_commutes g.toPowerAlgebra,
    fun _ => power_laws g.toPowerAlgebra,?_⟩
  obtain ⟨A,r,ea,large⟩ := row_interior l g.toPowerAlgebra h H.unit_mem (two_nat M)
  refine ⟨A,r,ea,?_⟩
  intro V hv ev
  obtain ⟨d,hd,k⟩ := ((h _).mp hv).2 _ ev
  obtain ⟨n,hn,z,v⟩ := nat_upper (M.laws.infinity.1.2 _ M.laws.infinity.1.1) hd
  have pos := z _ (empty_one M)
  obtain ⟨X,f,q⟩ := vector_table g l hn
  refine ⟨_,_,_,hn,pos,p,f,?_⟩
  intro r b u j hj
  obtain ⟨L,x,ml,e,t,o⟩ := q _ _ u _ hj
  have hx := word_mem e
  exact ⟨L,x,ml,e,t,fun bit => k _ hx (marked_small g l hn u hx o v bit),
    fun ha => unmarked_large g l ne hn pos u hj hx o (large _ ha)⟩

/-- Any nontrivial group supplies the coefficient at one site.
    All of its signed-word identities are retained by the whole guest. -/
theorem group_omitted (h : MissesPatterns M Z) (G : GroupCode M) {a : M.obj}
    (ha : M.mem a G.carrier) (ne : a ≠ G.id) :
    ∃ H : GroupCode M, ∃ t, Metrizable H t ∧ WeightLE H t M.K ∧
      (Abelian G → Abelian H) ∧ (∀ L, Satisfies G L → Satisfies H L) ∧ ¬ ReceivesOne Z H t := by
  obtain ⟨T,U,g,u,p⟩ := h
  obtain ⟨H,t,m,w,b,v,e⟩ := group_pattern g u G ha ne
  exact ⟨_,_,m,w,b,v,p H t e⟩

end IU1796.Lower
