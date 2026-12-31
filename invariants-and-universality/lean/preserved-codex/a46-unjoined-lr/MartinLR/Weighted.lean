import MartinLR.Weighted.Mean
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}

variable {L : Table M} {W : Real M}

/-- All finite orderings, indexed by length and with one-based ranks.
The first oracle supplies the weights and the second computes the codes. -/
def Ranked (X Y W : Real M) :=
  ∃ G : Fn M, Computes (bit Y) G ∧ (∀ n, Ordering n (G n)) ∧ FiniteCost X W G

theorem ordered (a : Semimeasure X L) (r : TLe W X)
    (lr : ∀ z, MartinLof B z → MartinLof X z) :
    ∃ G : Fn M, Computes (bit (jump (jump B))) G ∧ (∀ n, Ordering n (G n)) ∧
      ∃ C, Summable L W G C := by
  have d := actual_test a r
  have u := packed_list d
  have cap (n : N M) : stretch (Blocks.price (request (Actual L W)) n n) 1 ≤ pow n := by
    have k := ll (pack_charge d n) (actual_flat a r n n)
    rw [stretch_s] at k
    exact ll (leP _ _) k
  obtain ⟨Q,s,_,_,_,h,sub,b⟩ := Blocks.tag_cover lr u cap
  have v := unpack_budget h.pred s (fun n => b n n (refl _))
  obtain ⟨R,c,e⟩ := h
  let V := fun i j => R (cp (pack i) j)
  have l : Verifier B V := c.pre ((packPC ident.left).pair ident.right)
  have eq : unpack (Blocks.Excluded Q) = listed V := funext fun i => propext (e (pack i))
  rw [eq] at v
  obtain ⟨G,g,o,p⟩ := rank_from_enumeration a r l (by
    intro n w k j z
    rw [←eq]
    apply sub
    rw [request,show hi (pack (tag n w k j)) = tag n w k j from hi_cp _ _]
    exact ⟨rfl,⟨by simp only [Canonical,tag,lo_cp,hi_cp],z⟩⟩) v
  exact ⟨G,g,o,_,p⟩

/-- Section 1 of output-weighted-ranks. The LR assumption is the shared
ordinary inclusion, expanded here to avoid a duplicate Core dependency. -/
theorem weighted_ranks (lr : ∀ z, MartinLof B z → MartinLof X z) (r : TLe W X) :
    Ranked X (jump (jump B)) W :=
  ordered (uni_semi X) r lr

theorem Ranked.lower {Z : Real M} (h : Ranked X Y W) (r : TLe Z X) :
    Ranked Z Y W := by
  obtain ⟨G,g,o,p⟩ := h
  exact ⟨G,g,o,monotone r g.1 p⟩

theorem Ranked.upper {Z : Real M} (h : Ranked X Y W) (r : TLe Y Z) :
    Ranked X Z W := by
  obtain ⟨G,g,o,p⟩ := h
  exact ⟨G,Computes.trans r g,o,p⟩

/-- The input-weighted specialization used in the unjoined criterion.
At a fixed order K take Y to be hierarchy K X. -/
theorem ranked_fixed (r : TLe (jump (jump B)) Y)
    (lr : ∀ z, MartinLof B z → MartinLof (join X W) z) :
    Ranked X Y W :=
  ((weighted_ranks lr (join_r X W)).lower (join_l X W)).upper r

theorem ranked_fresh (a : Ranked X Y W) :
    ∃ G : Fn M, Computes (bit Y) G ∧ (∀ n, Ordering n (G n)) ∧ FiniteCost X W G ∧
      ∀ l, Thin (fun t => ¬ FiniteCost (join X t) W G) l := by
  obtain ⟨G,g,o,h⟩ := a
  exact ⟨G,g,o,h,fresh g.1 h⟩


theorem ranked_equiv {Z T : Real M} (x : TLe X Z) (z : TLe Z X) (y : TLe Y T) (t : TLe T Y) :
    Ranked X Y W ↔ Ranked Z T W :=
  ⟨fun r => (r.lower z).upper y,fun r => (r.lower x).upper t⟩

variable {R S₁ W₁ : Γ → Real M} {G : Γ → Fn M}

theorem universalD (r : RV A R) (n : Num A i) (s : Num A j) :
    Num A (fun z => universal (R z) (i z) (j z)) := by
  let e := uniSample (X:=blank M) ident.left ident.right.left ident.right.right
  have b := (FnV.fixed e.1).call ((cylD r s).cp (n.cp s))
  simp only [lo_cp,hi_cp] at b
  have h : (fun z => universal (sample (Cyl (R z) (j z))) (i z) (j z)) =
      (fun z => universal (R z) (i z) (j z)) :=
    funext fun _ => (uni_local (agreeCyl (sample_mem _)) _).symm
  rwa [h] at b

theorem orderingD (n : Num A i) (g : Num A j) :
    D A (fun z => Ordering (i z) (j z)) := by
  let w := Num.norm (V.last A)
  let v := Num.norm (V.last A.up)
  apply D.and
  · apply D.allN
    exact (levelD n.up w).imp (((Num.const 1).le (g.up.look w)).and
      ((g.up.look w).le (powD n.up)))
  apply D.allN; apply D.allN
  exact (levelD n.up.up w.up).imp ((levelD n.up.up v).imp
    (((g.up.up.look w.up).eq (g.up.up.look v)).imp (w.up.eq v)))

theorem summableD (x : RV A R) (w : RV A W₁) (g : FnV A G) (c : Num A i) :
    D A (fun z => Summable (universal (R z)) (W₁ z) (G z) (i z)) := by
  apply D.allN; apply D.allN
  let h := (Num.norm (V.last A)).up
  let s := Num.norm (V.last A.up)
  let n := Num.norm (V.last A.up.up)
  apply Num.le
  · apply sigmaD h
    exact timesD ((g.up.up.up.call n).look (cylD w.up.up.up n))
      (universalD x.up.up.up n s.up)
  exact stretchD c.up.up s

theorem finiteCostD (x : RV A R) (w : RV A W₁) (g : FnV A G) :
    D A (fun z => FiniteCost (R z) (W₁ z) (G z)) :=
  D.exN (summableD x.up w.up g.up (Num.norm (V.last A)))

theorem rankedD (x : RV A R) (y : RV A S₁) (w : RV A W₁) :
    D A (fun z => Ranked (R z) (S₁ z) (W₁ z)) := by
  let g : FnV A.up (fun z => val M z.2) :=
    Num.val (V.last A).up (Num.norm (V.last _))
  let i := Num.norm (V.last A.up)
  apply D.congr (p:=fun z => ∃ k : M.obj,
    Computes (bit (S₁ z)) (val M k) ∧ (∀ n, Ordering n (val M k n)) ∧
      FiniteCost (R z) (W₁ z) (val M k))
  · apply D.ex
    apply (D.comp y.up.bit g).and
    apply D.and
    · apply D.allN
      exact orderingD i (g.up.call i)
    exact finiteCostD x.up w.up g
  intro z
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_,h⟩
  rintro ⟨G,d,l,f⟩
  obtain ⟨k,rfl⟩ := d.1.repr
  exact ⟨k,d,l,f⟩
end MartinLR.Weighted
