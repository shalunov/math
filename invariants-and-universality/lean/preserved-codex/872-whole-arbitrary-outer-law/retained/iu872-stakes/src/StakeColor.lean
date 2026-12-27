import StakeLevels

/-! A positive closed monochromatic set for any internal coloring of
binary tapes. Only the subsequent array application uses tail invariance. -/
namespace IU872.ZF.Ops.Model
universe u
variable {V : Type u} {M : Ops V} (h : M.Model)
set_option maxHeartbeats 5000000
noncomputable section

theorem stake_monochrome (ad : h.AD) (T : V) :
    ∃ O, h.CoinPositive O ∧
      ((∀ t, M.E t h.tape → ¬ M.E t O → M.E t T) ∨
       (∀ t, M.E t h.tape → ¬ M.E t O → ¬ M.E t T)) := by
  obtain ⟨R,b,str⟩ := h.stake_strategy ad T
  obtain ⟨A,tab⟩ := h.st_ledger str
  let branch := fun t => ∀ n, M.E n M.N → StShadow M A n t
  obtain ⟨O,e⟩ := h.sep h.tape (fun t => ¬ branch t)
    (by unfold branch StShadow Bud Trim Quotes Ledger Same Sub; zf_form)
  have out (t) (ht : M.E t h.tape) (no : ¬ M.E t O) : branch t :=
    Classical.byContradiction fun bad => no ((e _).mpr ⟨ht,bad⟩)
  refine ⟨O,⟨fun _ m => ((e _).mp m).1,?_,M.succ M.two,
    h.ind.2 _ (h.ind.2 _ (h.ind.2 _ h.ind.1)),?_⟩,?_⟩
  · intro t to'
    obtain ⟨ht,miss⟩ := (e _).mp to'
    have stop : ∃ n, M.E n M.N ∧ ¬ StShadow M A n t :=
      Classical.byContradiction fun no => miss fun n hn =>
        Classical.byContradiction fun ne => no ⟨n,hn,ne⟩
    obtain ⟨n,hn,bad⟩ := stop
    obtain ⟨c,fc,ct⟩ := h.dyadic_restrict (h.nat_props hn).1 (h.space_iff.mp ht)
    refine ⟨n,c,hn,fc,ct,?_⟩
    intro u hu cu
    apply (e _).mpr
    refine ⟨hu,?_⟩
    intro all
    obtain ⟨x,y,p,q,bud,uy⟩ := all _ hn
    exact bad ⟨x,y,p,q,bud,same_join (h.use_prefix_same ht hu fc ct cu) uy⟩
  · intro P cap
    apply Classical.byContradiction
    intro no
    have cover (t) (ht : M.E t h.tape) (all : branch t) : M.E t P :=
      Classical.byContradiction fun np => no ⟨t,ht,fun to' => ((e _).mp to').2 all,np⟩
    obtain ⟨n,B,hn,bank,price⟩ := h.st_thin str tab cap cover
    exact h.st_large str tab hn bank price
  · cases b
    · exact .inl fun t ht no => h.st_color str tab ht (out _ ht no)
    · exact .inr fun t ht no => h.st_color str tab ht (out _ ht no)

end
end IU872.ZF.Ops.Model

namespace IU872.ZF.ZFAD
universe u
variable {V : Type u} {E : V → V → Prop} (z : ZFAD E)

theorem no_coin_split : ¬ z.model.CoinSplit := by
  rintro ⟨T,_,_,split⟩
  obtain ⟨O,pos,color⟩ := z.model.stake_monochrome z.rounds T
  obtain ⟨⟨x,hx,xo,xt⟩,⟨y,hy,yo,yt⟩⟩ := split _ pos
  exact color.elim (fun all => yt (all y hy yo)) (fun none => none x hx xo xt)

theorem array_zero_one {I a D q L : V} (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) : A.ZeroOne :=
  (A.decide_or_failure d).resolve_right fun bad => z.no_coin_split (A.coin_split d bad)

theorem array_ultra {I a D q L : V} (d : z.model.Degrees D q L)
    (A : z.model.ArrayData D q I a) : z.ops.Ultra (z.model.space I D) A.law :=
  A.ultra_iff.mpr ⟨A.meet,z.array_zero_one d A⟩

end IU872.ZF.ZFAD

