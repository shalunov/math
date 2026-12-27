import Tape872
import CodeCone

/-!
Internal codes for square-open sets. A numerical code for a square records
its side length and a finite sequence of row-prefix codes. Both levels use
the existing decoding relation for legal histories. Arbitrary open sets
are then coded by binary tapes marking the basic sets they contain.
-/
namespace IU872.ZF
universe u
variable {V : Type u} {E : V → V → Prop}
namespace Ops.Model
variable {M : Ops V} (h : M.Model) {I H n z w k u R t O : V}

set_option maxHeartbeats 4000000

/-- A partial internal table decoding every internal sequence of naturals. -/
private def PrefixTable (M : Ops V) (H : V) :=
  (∀ n p, M.E n M.N → M.IsFun p n M.N → ∃ k, M.E k M.N ∧ M.App H k p) ∧
  ∀ k p q, M.App H k p → M.App H k q → p = q

include h in
private theorem prefix_table : ∃ H, PrefixTable M H := by
  let decode := fun l p => h.PosIndex false l (M.op p p)
  have fo : M.FO (fun x : V × V => decode x.1 x.2) := by
    unfold decode PosIndex Hist Enc Pos
    simp only [Bool.false_eq_true, ite_false]
    zf_form
  obtain ⟨H,_,d⟩ := h.graph M.N (M.pow (h.prod M.N M.N)) decode fo
  refine ⟨H,?_,?_⟩
  · intro n p hn fp
    have legal : M.Legal false (M.op p p) := ⟨n,p,p,M.zero,hn,fp,fp,h.ind.1,rfl⟩
    obtain ⟨l,hl,e⟩ := h.legal_index legal
    refine ⟨l,hl,(d _ _).mpr ⟨hl,h.pow.mpr ?_,e⟩⟩
    intro x hx
    obtain ⟨i,j,hi,hj,rfl⟩ := fp.1 x hx
    exact h.op_mem.mpr ⟨(h.nat_props hn).1 _ hi,hj⟩
  · intro k p q a b
    have eq : M.op p p = M.op q q :=
      h.posIndex_unique ((d _ _).mp a).2.2 ((d _ _).mp b).2.2
    exact (h.op_inj.mp eq).1

private def RowCode (M : Ops V) (H z n i k : V) :=
  ∀ t, M.App z i t → ∃ p, M.App H k p ∧ M.Pref n t p

/-- Take the least admissible number independently in each row. A missing
row imposes no condition. This uses separation and foundation only. -/
private theorem row_codes (tab : PrefixTable M H) (hn : M.E n M.N)
    (hz : M.IsFun z I h.tape) :
    ∃ u, M.IsFun u n M.N ∧ ∀ i j, M.App u i j → RowCode M H z n i j := by
  let q := fun i k => RowCode M H z n i k ∧ ∀ j, M.E j k → ¬ RowCode M H z n i j
  have exists_code (i) : ∃ k, M.E k M.N ∧ RowCode M H z n i k := by
    by_cases hi : M.E i I
    · obtain ⟨t,ht,_,uniq⟩ := hz.2 i hi
      obtain ⟨p,hp,fp⟩ := h.pref_exists hn (h.tape_sub _ ht)
      obtain ⟨k,hk,pk⟩ := tab.1 n p hn fp
      exact ⟨k,hk,fun s a => ⟨p,pk,(uniq s a).symm ▸ hp⟩⟩
    · exact ⟨M.zero,h.ind.1,fun _ e => (hi (h.app_mem hz e).1).elim⟩
  have tot (i) (_ : M.E i n) :
      ∃ k, M.E k M.N ∧ q i k ∧ ∀ l, M.E l M.N → q i l → l = k := by
    obtain ⟨B,b⟩ := h.sep M.N (RowCode M H z n i) (by unfold RowCode Pref; zf_form)
    obtain ⟨a,ha,ra⟩ := exists_code i
    obtain ⟨k,bk,least⟩ := h.foundation ⟨a,(b _).mpr ⟨ha,ra⟩⟩
    obtain ⟨hk,rk⟩ := (b _).mp bk
    have low (j) (hj : M.E j k) : ¬ RowCode M H z n i j :=
      fun r => least j hj ((b _).mpr ⟨(h.nat_props hk).1 _ hj,r⟩)
    refine ⟨k,hk,⟨rk,low⟩,?_⟩
    intro l hl rl
    rcases h.compare_nat hk hl with kl|lk
    · exact (rl.2 _ kl rk).elim
    · exact (h.succ.mp lk).resolve_left (fun le => low l le rl.1)
  obtain ⟨u,fu,e⟩ := h.function n M.N q (by unfold q RowCode Pref; zf_form) tot
  exact ⟨u,fu,fun _ _ a => ((e _ _).mp a).2.2.1⟩

private def WindowCode (H z k : V) :=
  ∃ n l u, M.Enc h.pairTable n l k ∧ M.App H l u ∧ M.IsFun u n M.N ∧
    ∀ i j, M.E i M.N → M.App u i j → RowCode M H z n i j

/-- Each point in a square-open set has a numerical witness whose entire
fiber lies in the set. The table and relation are fixed for the whole space. -/
private theorem open_basis (sub : M.Sub I M.N) :
    ∃ R, ∀ O, M.SquareOpen I (h.space I h.tape) O →
      ∀ z, M.E z O → ∃ k, M.E k M.N ∧ M.App R z k ∧ ∀ w, M.App R w k → M.E w O := by
  obtain ⟨H,tab⟩ := h.prefix_table
  obtain ⟨R,_,spec⟩ := h.graph (h.space I h.tape) M.N (h.WindowCode H)
    (by unfold WindowCode RowCode Enc Pref; zf_form)
  refine ⟨R,?_⟩
  intro O ho z hz
  have zx := ho.1 _ hz
  obtain ⟨n,K,f,hn,c,ff,m,into⟩ := ho.2 _ hz
  obtain ⟨u,fu,rows⟩ := h.row_codes tab hn (h.space_iff.mp zx)
  obtain ⟨l,hl,lu⟩ := tab.1 _ _ hn fu
  obtain ⟨k,hk,e,_⟩ := h.pair_table_total hn hl
  refine ⟨k,hk,(spec _ _).mpr ⟨zx,hk,n,l,u,e,lu,fu,fun i j _ => rows i j⟩,?_⟩
  intro w rw'
  obtain ⟨wx,_,n',l',u',e',lu',_,rows'⟩ := (spec _ _).mp rw'
  obtain ⟨rfl,rfl⟩ := h.enc_inj e' e
  obtain rfl := tab.2 _ _ _ lu' lu
  apply into w wx
  intro i j v fv
  obtain ⟨i',j',hi,hin,hjn,eq⟩ := (c _).mp (h.app_mem ff fv).1
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  obtain ⟨d,_,ud,_⟩ := fu.2 i hin
  obtain ⟨r,zr,rv⟩ := m i j v fv
  obtain ⟨s,_,ws,_⟩ := (h.space_iff.mp wx).2 _ hi
  obtain ⟨p,hp,pr⟩ := rows _ _ ud r zr
  obtain ⟨q,hq,qs⟩ := rows' _ _ (sub i hi) ud s ws
  obtain rfl := tab.2 _ _ _ hp hq
  obtain ⟨a,b,_,sv,eq⟩ := (qs _).mp ((pr _).mpr ⟨j,v,hjn,rv,rfl⟩)
  obtain ⟨rfl,rfl⟩ := h.op_inj.mp eq
  exact ⟨s,ws,sv⟩

private def OpenRead (M : Ops V) (R t O : V) :=
  ∀ z, M.E z O ↔ ∃ k, M.App R z k ∧ M.App t k M.zero

include h in
private theorem read_eq {O' : V} (a : OpenRead M R t O) (b : OpenRead M R t O') : O = O' :=
  h.ext fun z => (a z).trans (b z).symm

private theorem open_codes (sub : M.Sub I M.N) :
    ∃ R, ∀ O, M.SquareOpen I (h.space I h.tape) O → ∃ t, M.E t h.tape ∧ OpenRead M R t O := by
  obtain ⟨R,basis⟩ := h.open_basis sub
  refine ⟨R,?_⟩
  intro O ho
  let inside := fun k => ∀ w, M.App R w k → M.E w O
  let p := fun k v => (inside k ∧ v = M.zero) ∨ (¬ inside k ∧ v = M.succ M.zero)
  have tot (k) (_ : M.E k M.N) :
      ∃ v, M.E v M.two ∧ p k v ∧ ∀ w, M.E w M.two → p k w → w = v := by
    by_cases i : inside k
    · exact ⟨_,h.zero_bit,.inl ⟨i,rfl⟩,fun _ _ e => (e.resolve_right (fun a => a.1 i)).2⟩
    · exact ⟨_,h.one_bit,.inr ⟨i,rfl⟩,fun _ _ e => (e.resolve_left (fun a => i a.1)).2⟩
  obtain ⟨t,ft,s⟩ := h.function M.N M.two p (by unfold p inside; zf_form) tot
  refine ⟨t,h.space_iff.mpr ft,?_⟩
  intro z
  constructor
  · intro hz
    obtain ⟨k,hk,a,incl⟩ := basis O ho _ hz
    exact ⟨k,a,(s _ _).mpr ⟨hk,h.zero_bit,.inl ⟨incl,rfl⟩⟩⟩
  · rintro ⟨k,a,b⟩
    have incl := (((s _ _).mp b).2.2.resolve_right (fun e => h.succ_ne_zero e.2.symm)).1
    exact incl _ a

/-- Only tapes for open sets satisfying the requested relation are eligible. -/
private theorem eligible_codes (sub : M.Sub I M.N)
    (P : V → V → Prop) (fo : M.FO (fun a : V × V => P a.1 a.2))
    (ex : ∀ n, M.E n M.N → ∃ O, M.SquareOpen I (h.space I h.tape) O ∧ P n O) :
    ∃ R A, (∀ n, M.E n M.N → ∃ t, M.E t h.tape ∧ M.App A n t) ∧
      ∀ n t, M.App A n t → ∃ O, M.E O (M.pow (h.space I h.tape)) ∧ P n O ∧ OpenRead M R t O := by
  obtain ⟨R,codes⟩ := h.open_codes sub
  let q := fun n t => ∃ O, P n O ∧ OpenRead M R t O ∧ M.SquareOpen I (h.space I h.tape) O
  have fq : M.FO (fun a : V × V => q a.1 a.2) := by
    unfold q
    apply FO.ex
    apply FO.and
    · exact FO.subst₂ (p := P) fo (.prev (.prev .root)) .last
    apply FO.and
    · unfold OpenRead
      zf_form
    · unfold SquareOpen Cells IsFun Matches Sub
      zf_form
  obtain ⟨A,_,a⟩ := h.graph M.N h.tape q fq
  refine ⟨R,A,?_,?_⟩
  · intro n hn
    obtain ⟨O,ho,p⟩ := ex _ hn
    obtain ⟨t,ht,c⟩ := codes _ ho
    exact ⟨t,ht,(a _ _).mpr ⟨hn,ht,O,p,c,ho⟩⟩
  · intro n t e
    obtain ⟨_,_,O,p,c,ho⟩ := (a _ _).mp e
    exact ⟨O,h.pow.mpr ho.1,p,c⟩

include h in
private theorem decode_selected {f X : V} (P : V → V → Prop) (fo : M.FO (fun a : V × V => P a.1 a.2))
    (hf : M.IsFun f M.N h.tape)
    (selected : ∀ n t, M.App f n t → ∃ O, M.E O (M.pow X) ∧ P n O ∧ OpenRead M R t O) :
    ∃ g, M.IsFun g M.N (M.pow X) ∧ ∀ n O, M.App g n O → P n O := by
  let d := fun n O => P n O ∧ ∃ t, M.App f n t ∧ OpenRead M R t O
  have fd : M.FO (fun a : V × V => d a.1 a.2) := by
    unfold d
    apply FO.and fo
    unfold OpenRead
    zf_form
  have tot (n) (hn : M.E n M.N) :
      ∃ O, M.E O (M.pow X) ∧ d n O ∧ ∀ B, M.E B (M.pow X) → d n B → B = O := by
    obtain ⟨t,_,nt,ut⟩ := hf.2 _ hn
    obtain ⟨O,ho,p,c⟩ := selected _ _ nt
    refine ⟨O,ho,⟨p,t,nt,c⟩,?_⟩
    rintro B _ ⟨_,u,nu,b⟩
    obtain rfl := ut _ nu
    exact h.read_eq b c
  obtain ⟨g,fg,s⟩ := h.function _ _ d fd tot
  exact ⟨g,fg,fun _ _ a => ((s _ _).mp a).2.2.1⟩

end Ops.Model

namespace ZFAD
variable (z : ZFAD E) {I : V}

/-- The original internal real-choice consequence of AD selects the codes.
Decoding by separation gives one graph of opens in the same structure. -/
theorem dyadic_choose_opens (sub : z.ops.Sub I z.ops.N)
    (P : V → V → Prop) (fo : z.ops.FO (fun a : V × V => P a.1 a.2))
    (ex : ∀ n, E n z.ops.N → ∃ O, z.ops.SquareOpen I (z.model.space I z.model.tape) O ∧ P n O) :
    ∃ f, z.ops.IsFun f z.ops.N (z.ops.pow (z.model.space I z.model.tape)) ∧
      ∀ n O, z.ops.App f n O → P n O := by
  obtain ⟨R,A,tot,eligible⟩ := z.model.eligible_codes sub P fo ex
  obtain ⟨f,hf,s⟩ := z.choice (z.model.sub_count (I := z.ops.N) (fun _ e => e)) A tot
  exact z.model.decode_selected (R := R) P fo hf (fun n t a => eligible n t (s n t a))

end ZFAD
end IU872.ZF
