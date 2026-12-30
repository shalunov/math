import FirstJump.Internal.Shifted.Minimum
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace FirstJump.Internal.Shifted
open Classical RR.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4800
variable {Γ : Type u} {A : Ctx M Γ} {x y z : Γ → Real M} {i j k : Γ → N M}

open Computes RR.Internal.Listing.Lottery.Shift.Energy
variable {b X Y c m : Real M} {H : N M → Prop} {C : Real M → Prop} {n : N M}

/-- A computable predicate on canonical prefixes, with failure at any
one prefix excluding the branch. Prefixes need not be pruned. -/
def ClosedCode (X : Real M) (C : Real M → Prop) :=
  ∃ H, Check (bit X) H ∧ ∀ c, C c ↔ ∀ n, H (Cyl c n)

theorem ClosedCode.open_code (h : ClosedCode X C) :
    ∃ U, TLe U X ∧ ∀ c, C c ↔ ¬OpenAt U 0 c := by
  obtain ⟨H,d,t⟩ := h
  obtain ⟨T,v,q⟩ := check_real d
  refine ⟨Exit.treeOpen T,Exit.treeOpenPC v,fun c => ?_⟩
  rw [t,Exit.outside]
  constructor
  · rintro f ⟨i,j⟩
    exact nz (((bit_one ..).mpr ((q _).mpr (f i))).symm.trans j)
  intro r i
  apply (q _).mp
  apply Classical.byContradiction
  intro w
  exact r ⟨i,by rw [bit,ite_eq_right w]⟩

def K (b : Real M) (C : Real M → Prop) (m : Real M) :=
  ∃ c, C c ∧ ¬OpenAt (Joint.test (join b c)) 0 m

theorem KD {C : Real M → Prop} (d : Region M C) (u : RV A x) (v : RV A y) :
    D A (fun z => K (x z) C (y z)) := by
  apply D.exR
  let c := RV.view (V.last A)
  exact (d c).and (openD (Joint.testD (u.up.join c)) (Num.const _) v.up).neg

theorem project_nonempty (b : Real M) (h : ∃ c, C c) : ∃ m, K b C m := by
  obtain ⟨c,d⟩ := h
  let X := join b c
  have p : (1 : N M) < pow 1 := by
    rw [pow,show (1 : N M) = S 0 from rfl,stretch_s,stretch_zero,ps,p0]
    exact next _
  obtain ⟨m,u⟩ := survivor (U:=Joint.test X) p (Joint.paid (Joint.mark X) 0)
  exact ⟨m,c,d,u⟩

theorem K.random (v : K b C m) :
    ∃ c, C c ∧ MartinLof (join b c) m := by
  obtain ⟨c,h,t⟩ := v
  exact ⟨c,h,(Joint.test_exact _ _).mpr (fun w => t (w 0))⟩

def Pass (b : Real M) (H : N M → Prop) (n : N M) (c m : Real M) :=
  (∀ i, i < n → H (Cyl c i)) ∧ ¬stage (Joint.test (join b c)) 0 n m

theorem passD (d : Check (bit X) H) (b m : Real M) :
    ChoiceDef M (fun n c => Pass b H n c m) := by
  intro Γ A n c t r
  apply D.and
  · apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt t.up).imp (d.localPred (cylD r.up i))
  exact (stageD (Joint.testD ((RV.const b).join r)) (Num.const _) t (RV.const m)).neg

theorem pass_mono {j : N M} (u : j ≤ n) (h : Pass b H n c m) : Pass b H j c m :=
  ⟨fun _ l => h.1 _ (tll l u),fun v => h.2 (stage_mono u _ v)⟩

theorem pass_local {r z : Real M} (a : Agree c r n) (l : Agree m z n)
    (h : Pass b H n c m) : Pass b H n r z := by
  refine ⟨fun i w => by rw [←cyl_eq (a.mono (.inr w))];exact h.1 i w,fun q => h.2 ?_⟩
  have v : Agree (join b c) (join b r) n :=
    (join_agree (fun _ _ => rfl) a).mono (leP _ _)
  exact (Joint.same_stage v 0 m).mpr (stageL _ _ _ _ _ (fun i j => (l i j).symm) q)

def projected (b : Real M) (H : N M → Prop) (w : N M) :=
  ∃ v, v < S (lastWord (lo w)) ∧ Level (lo w) v ∧ Pass b H (lo w) (sample v) (sample w)

theorem project_iff (e : ∀ c, C c ↔ ∀ n, H (Cyl c n)) (d : Check (bit X) H) :
    K b C m ↔ ∀ n, projected b H (Cyl m n) := by
  constructor
  · rintro ⟨c,a,r⟩ n
    unfold projected
    rw [show lo (Cyl m n) = n from lo_tab _ _]
    refine ⟨_,ltS.mpr (level_le _ _ ⟨c,rfl⟩),⟨c,rfl⟩,
      pass_local (agreeCyl (sample_mem _)) (agreeCyl (sample_mem _)) ?_⟩
    exact ⟨fun i _ => (e c).mp a i,fun w => r (stage_open _ w)⟩
  intro h
  apply Classical.byContradiction
  intro t
  let G := fun n c => ¬ Pass b H n c m
  have l (n) : Local n (G n) :=
    Local.neg fun _ _ a => pass_local a (fun _ _ => rfl)
  have u (c) : ∃ n, G n c := by
    apply Classical.byContradiction
    intro r
    have a (n) : Pass b H n c m := not_not.mp (fun q => r ⟨n,q⟩)
    apply t
    refine ⟨c,(e c).mpr (fun i => (a (S i)).1 i (next _)),fun w => ?_⟩
    obtain ⟨n,q⟩ := (covered ..).mp w
    exact (a n).2 q
  obtain ⟨n,g⟩ := bounded_stage (P:=G) (fun i c => (passD d b m i c).neg) l
    (fun _ _ s _ w q => w (pass_mono s q)) u
  obtain ⟨v,_,_,y⟩ := h n
  rw [show lo (Cyl m n) = n from lo_tab _ _] at y
  exact g _ (pass_local (fun _ _ => rfl) (fun i k => (agreeCyl (sample_mem (Cyl m n)) i k).symm) y)

theorem join_prefixPC {a t : Fn M} (u : TLe b X)
    (v : Computes (bit X) a) (d : Computes (bit X) t) :
    Computes (bit X) (fun i => Cyl (join b (sample (a i))) (t i)) := by
  apply Computes.tab (r:=fun i => bit (join b (sample (a i)))) d
  have z := (compDiv (bit X)).ap ident.right
  apply (z.right.ifz (Computes.ap u z.left) (samplePC (v.ap ident.left) z.left)).cong
  intro i
  change (if hi (div2 (hi i)) = 0 then bit b (lo (div2 (hi i))) else
    bit (sample (a (lo i))) (lo (div2 (hi i)))) = _
  rcases parity (hi i) with ⟨j,h|h⟩
  · rw [h,div_even,hi_cp,lo_cp,ite_eq_left rfl];exact (join_spec _ _ _).1.symm
  rw [h,div_odd,hi_cp,lo_cp,ite_eq_right nz];exact (join_spec _ _ _).2.symm

theorem projectedPC (u : TLe b X) (d : Check (bit X) H) :
    Check (bit X) (projected b H) := by
  apply checkSome (T:=fun w v => Level (lo w) v ∧ Pass b H (lo w) (sample v) (sample w))
    _ (lastWordPC ident.left).succ
  apply (levelPC ident.left.left ident.right).both
  apply Check.both
  · exact checkEvery (T:=fun i j => H (Cyl (sample (hi i)) j))
      (d.pre (Joint.prefix_check ident.left.right ident.right)) ident.left.left
  apply (Joint.stage_check (join_prefixPC u ident.right ident.left.left)
    (kon 0) ident.left.left ident.left).neg.congr
  intro i
  exact not_congr (Joint.same_stage (agreeCyl (sample_mem _)) _ _).symm

/-- The same code computes the entire projected class. No name witnessing
membership of the minimum is used by the projection machine. -/
theorem effective_projection (u : TLe b X) (d : ClosedCode X C) :
    ClosedCode X (K b C) := by
  obtain ⟨H,t,e⟩ := d
  exact ⟨projected b H,projectedPC u t,fun _ => project_iff e t⟩

theorem common_minimum (u : TLe b X) (d : ClosedCode X C) (h : ∃ c, C c) :
    ∃ m, Minimum (K b C) m ∧ (∃ c, C c ∧ MartinLof (join b c) m) ∧
      ∀ Y, TLe b Y → ClosedCode Y C →
        ∃ U, TLe U Y ∧ Minimum (fun r => ¬OpenAt U 0 r) m := by
  obtain ⟨U,_,p⟩ := (effective_projection u d).open_code
  have l : K b C = fun r => ¬OpenAt U 0 r := funext fun r => propext (p r)
  have e := project_nonempty b h
  rw [l] at e
  obtain ⟨m,a,g⟩ := Minima.Internal.least_closed e
  have s : Minimum (K b C) m := by rw [l];exact ⟨a,g⟩
  refine ⟨m,s,K.random s.1,fun Y t v => ?_⟩
  obtain ⟨V,c,e⟩ := (effective_projection t v).open_code
  exact ⟨V,c,by rw [←show K b C = fun r => ¬OpenAt V 0 r from funext fun r => propext (e r)];exact s⟩

end FirstJump.Internal.Shifted
