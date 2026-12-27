import IU8113Prefix

open IU16410 IU823FO IU821FO IU8111 Classical
noncomputable section
namespace IU8113
universe u
variable {M : Model.{u}} {F I : M.obj}
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000


theorem large_positive {U : Real M} {k : N M} (l : Large U k) : PositiveClosed U := by
  apply byContradiction
  intro t
  obtain ⟨a,e⟩ : ∃ a, pow k = S a := by
    rcases casesN (pow k) with h|h
    · exact (ne_of_lt (pow_pos k) h.symm).elim
    exact h
  have u : ¬ Cap U k a := fun c => t ⟨k,a,by rw [e]; exact next _,c⟩
  obtain ⟨m,v⟩ := floor_hit u
  let P := fun r => ¬ stage U 0 m r
  have d : Region M P := fun x => (stageR _ _ _ x).neg
  have s : Local m P := (stageL _ _ _).neg
  have eq : pow m = plus (charge U 0 m) (size P m) := by
    have f : size (fun _ : Real M => True) m = pow m := by
      have z : slice (fun _ : Real M => True) m = Level m := by
        funext w
        exact propext ⟨fun ⟨x,h,_⟩ => ⟨x,h⟩,fun ⟨x,h⟩ => ⟨x,h,trivial⟩⟩
      rw [size,z,(level_count m).value]
    rw [← f]
    exact size_add (stageR _ _ _) d (stageL _ _ _) (fun _ y z => z y)
      (fun _ => iff_of_true trivial (Classical.em _))
  have bound : stretch (size P m) k ≤ pow m := by
    apply drop_add (a:=stretch a m)
    apply ll (monoL _ v)
    rw [← stretch_add,← eq,scaled_pow,e,show S a = plus a 1 by rw [show (1:N M)=S 0 from rfl,ps,p0],
      stretch_add]
    exact refl _
  obtain ⟨z,q⟩ := exact_mask d m
  obtain ⟨x,g,h⟩ := l (finiteOpen z) (q.legal d s bound)
  exact h ((finiteOpen_eq _ _ _).mpr ((q.bans s _).mpr (fun r => g (stage_open _ r))))

theorem positive_iff {U : Real M} (ad : AD M) :
    PositiveClosed U ↔ ¬ Fair (OpenAt U 0) := by
  refine ⟨positive_not_fair,fun h => ?_⟩
  obtain ⟨k,p⟩ := not_forall.mp (fun v => h (prefix_to_fair ad v))
  exact large_positive ((large_iff _ _).mpr p)

theorem indicator (M : Model.{u}) (B : M.obj) :
    ∃ R, Total M R ∧ ∀ x y : Real M, Rel R x y → (bit y 0 = 1 ↔ M.mem x.v B) := by
  let z := fun t => if M.mem t B then M.omega else M.empty
  have d : V (base M) z := V.ite ((V.root _).mem (V.const _)) (V.const _) (V.const _)
  obtain ⟨R,r⟩ := replace (IU882.C M) ((V.root M).ord d)
  refine ⟨R,fun x => ?_,fun x y h => ?_⟩
  · have p : M.sub (z x.v) M.omega := by
      unfold z
      split
      · exact fun _ => id
      exact (IU882.blank M).sub
    exact ⟨⟨_,p⟩,(r _).mpr ⟨x.v,(IU882.C_spec _).mpr ⟨x,rfl⟩,rfl⟩⟩
  obtain ⟨v,_,w⟩ := (r _).mp h
  obtain ⟨rfl,e⟩ := op_inj (M:=M) w
  rw [bit_one,e]
  unfold z
  split
  next a => exact iff_of_true (N.ok _) a
  next a => exact iff_of_false (M.empty_spec _) a

theorem compact_positive (ad : AD M) (B : M.obj)
    (h : ¬ Fair (fun r : Real M => M.mem r.v B)) :
    ∃ U : Real M, PositiveClosed U ∧ ∀ r : Real M, M.mem r.v B → OpenAt U 0 r := by
  obtain ⟨R,t,p⟩ := indicator M B
  obtain ⟨G,g⟩ := best_pieces ad R
  apply byContradiction
  intro n
  apply h
  apply prefix_to_fair ad
  intro k
  let D := fun i x => ¬Env M G i x ∧ ¬M.mem x.v B
  have d : ChoiceDef M D := fun i x => (envD G i x).neg.and (x.v.mem (V.const _)).neg
  have s (i) : Thin (D i) (plus (S k) (S i)) := by
    obtain ⟨C,c⟩ := (g i).1
    obtain ⟨U,e⟩ := solo_open (P:=fun x => Env M G i x ∨ OpenAt C 0 x)
      (fun x => (openR _ _ x).or (openR _ _ x)) ((openO _ _).either (openO _ _))
    have a (x) (u : ¬Env M G i x) : M.mem x.v B ↔ OpenAt C 0 x := by
      obtain ⟨y,v,r⟩ := c x u
      exact (p _ _ v).symm.trans (r 0)
    have q : ¬PositiveClosed U := by
      intro l
      apply n
      refine ⟨U,l,fun x v => (e _).mpr ?_⟩
      by_cases r : Env M G i x
      · exact .inl r
      exact .inr ((a _ r).mp v)
    have j : Thin (fun x => ¬OpenAt U 0 x) (plus (S k) (S i)) :=
      fair_to_prefix (not_not.mp (fun v => q ((positive_iff ad).mpr v))) _
    exact j.sub fun x u y => ((e _).mp y).elim u.1 (fun f => u.2 ((a _ u.1).mpr f))
  apply ((thin_residual ad t g (S k)).either (thin_sum ad d s)).sub
  intro x u
  by_cases r : Residual M G x
  · exact .inl r
  obtain ⟨i,v⟩ := not_forall.mp r
  exact .inr ⟨i,v,u⟩

theorem unit_iff_images (ad : AD M) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F)
    (i : IncidenceOf M F I) : (¬ Delta M I 0 1) ↔ FullImages M F := by
  refine ⟨fun h d hd => ?_,images_unit hf i⟩
  obtain ⟨c,rfl⟩ := (IU882.deg_spec _).mp hd
  apply byContradiction
  intro g
  obtain ⟨U,⟨k,a,p,t⟩,e⟩ := compact_positive ad _ g
  apply h
  refine ⟨k,a,p,c,U,fun x l r w => e r ?_,by rwa [zp]⟩
  exact (M.union_spec _ _).mpr ⟨_,on_cone hf _ _ l,(incidence_read hf i x r).mp w⟩

theorem images_iff_moving (ad : AD M)
    (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) :
    FullImages M F ↔ MovingHits M F := by
  obtain ⟨I,i,_,_,_,_,e⟩ := graph_unit_cut ad hf
  exact (unit_iff_images ad hf i).symm.trans e

/-- The first three clauses with one internal graph and one internal
dyadic cut. Every event in the model is allowed. -/
theorem images_of_martin_1_2_3 (M : Model.{u}) (ad : RawAD M)
    (F : M.obj) (hf : IU882.Maps M (IU882.Deg M) (IU882.Deg M) F) :
    ∃ U V L, IU882.Ultra M (IU882.Deg M) U ∧ IU882.Martin M U ∧
      IU882.Ultra M (IU882.Deg M) V ∧ PushLaw M F U V ∧ CoinLaw M L ∧
      (V = L ↔ FullImages M F) ∧ (FullImages M F ↔ MovingHits M F) ∧
      ∃ I, IncidenceOf M F I ∧
        (∀ x y : Real M, Member M I x y ↔ M.mem y.v (read M F (degree x))) ∧
        ∃ r : Real M, HasCut r (Delta M I) ∧
          (∃ c : Real M, ∀ b, TLe c b → HasCut r (Content M I b)) ∧
          ((¬ Delta M I 0 1) ↔ FullImages M F) ∧
          ((¬ Delta M I 0 1) ↔ MovingHits M F) := by
  have a := (raw_ad_iff M).mp ad
  obtain ⟨U,V,L,u,m,v,p,l,_,e,_⟩ := images_of_martin_1_2 M ad F hf
  obtain ⟨I,i,q,r,d,c,t⟩ := graph_unit_cut a hf
  have s := unit_iff_images a hf i
  exact ⟨U,V,L,u,m,v,p,l,e,s.symm.trans t,I,i,q,r,d,c,s,t⟩

end IU8113
