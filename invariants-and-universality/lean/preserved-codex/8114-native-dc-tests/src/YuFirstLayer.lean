import YuCapped

/-! Exact cut of the capped machine bank. Each finite subunion is bounded
by a finite geometric sum. Its internal CE names include the actual counts. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}

namespace Oracle

def KeptAt (x : Real M) (e n : N M) (r : Real M) :=
  ∃ m, m ≤ n ∧ Affordable x e m ∧ Seen x e (S e) m r

theorem keptD (x : Real M) (e : Num A i) (n : Num A j) (r : RV A y) :
    D A (fun z => KeptAt x (i z) (j z) (y z)) := by
  apply D.exN
  let m := Num.norm (V.last A)
  exact (m.le n.up).and ((affordableD x e.up m).and (seenD x e.up e.s.up m r.up))

theorem keptR (x : Real M) (e n : N M) : Region M (KeptAt x e n) :=
  fun r => keptD _ (Num.const _) (Num.const _) r

theorem keptSeq (x : Real M) (n : N M) :
    SeqDef M (fun e => slice (KeptAt x e n) n) := by
  intro Γ A i j e w
  apply D.exR
  let r := RV.view (V.last A)
  exact (w.up.eq (cylD r (Num.const _))).and (keptD x e.up (Num.const _) r)

theorem kept_bound (x : Real M) (e n : N M) :
    stretch (size (KeptAt x e n) n) (S (S e)) ≤ pow n := by
  let P (i : N M) := ∃ m, i ≤ m ∧ m ≤ n ∧ Affordable x e m
  have d : LocalPred M P := by
    intro Γ A i p
    apply D.exN
    let m := Num.norm (V.last A)
    exact (p.up.le m).and ((m.le (Num.const _)).and (affordableD x (Num.const _) m))
  by_cases b : P 0
  · obtain ⟨k,⟨m,a,l,h⟩,c⟩ := max_index d b
      ⟨S n,fun i ⟨_,u,v,_⟩ => ltS.mpr (ll u v)⟩
    have s : ∀ r, KeptAt x e n r → Seen x e (S e) m r := by
      rintro r ⟨t,u,v,z⟩
      exact seen_mono ((total _ _).resolve_right
        (fun y => c ⟨t,Sle.mpr (llt a y),u,v⟩)) z
    apply ll (stretch_mono _ (size_mono (keptR _ _ _) (seenR _ _ _ _) n s))
    obtain ⟨p,rfl⟩ := apart l
    rw [size_scale (seenR _ _ _ _) (seenL _ _ _ _),stretch_swap,pow,stretch_assoc]
    exact stretch_mono p h
  have z : size (KeptAt x e n) n = 0 :=
    (Card.zero (P:=slice (KeptAt x e n) n)
      (fun _ ⟨_,_,m,l,h,_⟩ => b ⟨m,zle _,l,h⟩)).value
  rw [z,zero_stretch]
  exact zle _

theorem half {x U : Real M} (h : Bank x U) : Cap U 1 1 := by
  intro n
  let F := fun e => slice (KeptAt x e n) n
  have d : SeqDef M F := keptSeq x n
  have w : ∀ e v, F e v → Level n v := fun _ _ ⟨a,b,_⟩ => ⟨a,b⟩
  have sub : ∀ v, Hit U 0 n v → Rows F n v := by
    rintro _ ⟨a,rfl,u,l,b,t⟩
    obtain ⟨e,q,r,z⟩ := (h u).mp b
    exact ⟨e,tll q l,a,rfl,lo u,l,r,seenL _ _ _ _ _ _ ((sample_mem u).same t) z⟩
  apply ll (stretch_mono _ ((hit_count U 0 n).subset (rows_card d w n) sub))
  apply geom_sum d w
  intro i
  rw [show (1 : N M) = S 0 from rfl,sp,zp]
  exact kept_bound _ _ _

end Oracle

open Computes
variable {X U : Real M} {a b : Fn M}

/-- For canonical names the least witness is one of the actual prefixes.
In the machine bank even a noncanonical name has the same registration
as the canonical word it denotes. -/
theorem prefix_bank {x : Real M} (h : Oracle.Bank x U) (r : Real M) (n : N M) :
    stage U 0 n r ↔ ∃ t, t < S n ∧ Mark U 0 (Cyl r t) := by
  constructor
  · rintro ⟨w,v,p,l⟩
    obtain ⟨e,b,d,s⟩ := (h w).mp p
    refine ⟨lo w,ltS.mpr v,(h _).mpr ⟨e,?_,?_,?_⟩⟩
    · rwa [Cyl,lo_tab]
    · rwa [Cyl,lo_tab]
    rw [Cyl,lo_tab]
    have sr := Oracle.seenL _ _ _ _ _ r ((sample_mem w).same l) s
    exact Oracle.seenL _ _ _ _ _ _ (agreeCyl (sample_mem (Cyl r (lo w)))) sr
  rintro ⟨t,v,p⟩
  exact ⟨_,by rw [Cyl,lo_tab]; exact ltS.mp v,p,own _ _⟩

theorem hitSlicePC (r : TLe U X) (h : Oracle.Bank X U)
    (n : Computes (bit X) a) (w : Computes (bit X) b) :
    Check (bit X) (fun i => slice (stage U 0 (a i)) (a i) (b i)) := by
  apply Check.congr (P:=fun i => Level (a i) (b i) ∧
    ∃ t, t < S (a i) ∧ Mark U 0 (Cyl (sample (b i)) t))
  · apply (levelPC n w).both
    apply checkSome (T:=fun i t => Mark U 0 (Cyl (sample (b i)) t)) _ n.succ
    have z := Computes.tab (r:=fun i => bit (sample (b (lo i)))) ident.right
      (samplePC (w.ap ident.left.left) ident.right)
    exact (Check.eq (Computes.ap r ((kon 0).pair z)) (kon 1)).congr fun _ => bit_one
  intro i
  rw [slice_iff (stageL _ _ _),prefix_bank h]

theorem CE_bank (r : TLe U X) (h : Oracle.Bank X U) : CE X U := by
  let P := fun n => slice (stage U 0 n) n
  have c : Check (bit X) (fun i => P (lo i) (hi i)) := hitSlicePC r h ident.left ident.right
  have l : ∀ i w, P i w → Level i w := fun _ _ ⟨a,b,_⟩ => ⟨a,b⟩
  let g := fun i w => if P i w then (1 : N M) else 0
  have m := Computes.tab (r:=g) (lastWordPC (o:=bit X) ident).succ (c.choose (kon 1) (kon 0))
  refine ⟨_,m.pair (countLevelPC (T:=P) c ident l),fun n => ?_⟩
  rw [lo_cp,hi_cp]
  refine ⟨fun w => ?_,rfl⟩
  have a : Inside (g n) := graph_exists (Num.cond
    (testRow (T:=P) c n (Num.norm (V.root M))) (Num.const 1) (Num.const 0))
  rw [Mask,lo_tab]
  change _ ↔ P n w
  by_cases b : w < S (lastWord n)
  · rw [look_tab a b]
    by_cases z : P n w <;> simp [b,g,z,nz]
  exact iff_of_false (fun t => b t.1) (fun t => b (ltS.mpr (level_le _ _ (l _ _ t))))

theorem first_layer (x : Real M) :
    ∃ U, TLe U x ∧ Oracle.Bank x U ∧ CE x U ∧ Cap U 1 1 ∧
      ∀ r, ¬ OpenAt U 0 r → Oracle.Random x r := by
  obtain ⟨U,r,b⟩ := Oracle.make_bank x
  exact ⟨U,r,b,CE_bank r b,Oracle.half b,fun _ => Oracle.avoided b⟩

end IU8114
