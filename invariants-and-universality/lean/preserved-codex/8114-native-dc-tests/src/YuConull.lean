import YuFixedNull

/-! The two presentations of relative tests coincide. For each oracle,
the actual set of exceptions in M has arbitrarily small internal open
covers. The proof counts all programs of M, including nonstandard codes. -/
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
variable {X W : Real M} {e : N M}
open Computes

def padded (x : Real M) (e i : N M) :=
  if Seen x e (lo i) (lo (hi i)) (sample (hi i)) then cp 1 (hi i) else 0

theorem paddedPC (x : Real M) (e : N M) : Computes (bit x) (padded x e) :=
  (seenPC (X:=x) (kon e) ident.left ident.right.left ident.right).choose
    ((kon 1).pair ident.right) (kon 0)

theorem padded_mark (v : Enumerates (padded X e) W) (j w : N M) :
    Mark W j w ↔ Seen X e j (lo w) (sample w) := by
  rw [v]
  simp only [padded,hi_cp,lo_cp]
  constructor
  · rintro ⟨t,h⟩
    split at h
    · rwa [← (cp_inj h).2]
    exact (tagged_ne _ h).elim
  exact fun d => ⟨w,ite_eq_left d⟩

theorem padded_stage (v : Enumerates (padded X e) W) (j n : N M) (r : Real M) :
    stage W j n r ↔ Seen X e j n r := by
  constructor
  · rintro ⟨w,l,m,c⟩
    exact seen_mono l (seenL _ _ _ _ _ r ((sample_mem w).same c) ((padded_mark v _ _).mp m))
  intro h
  refine ⟨Cyl r n,by rw [Cyl,lo_tab]; exact refl _,(padded_mark v _ _).mpr ?_,own _ _⟩
  rw [Cyl,lo_tab]
  exact seenL _ _ _ _ r _ (agreeCyl (sample_mem (Cyl r n))) h

theorem random_iff (x r : Real M) : MartinLof x r ↔ Random x r := by
  refine ⟨fun h e d => ?_,native_random⟩
  obtain ⟨W,v⟩ := represents (paddedPC x e).1
  have t : Budget W := by
    intro j n
    change stretch (size (stage W j n) n) _ ≤ _
    rw [show stage W j n = Seen x e j n from funext fun a => propext (padded_stage v j n a)]
    exact d _ _
  obtain ⟨j,q⟩ := h _ _ (paddedPC x e) v t
  refine ⟨j,fun u => q ?_⟩
  obtain ⟨n,b⟩ := (seen_iff _ _ _ _).mp u
  exact stage_open _ ((padded_stage v j n r).mpr b)

theorem testD (x : Real M) (a : Num A i) : D A (fun z => Test x (i z)) := by
  apply D.allN; apply D.allN
  let j := (Num.norm (V.last A)).up
  let n := Num.norm (V.last A.up)
  have c : Num A.up.up (fun z => size (Seen x (i z.1.1) (asN M z.1.2) (asN M z.2)) (asN M z.2)) := by
    apply countD (P:=fun z : (Γ × M.obj) × M.obj => slice (Seen x (i z.1.1) (asN M z.1.2) (asN M z.2)) (asN M z.2))
    apply D.exR
    let w := (Num.norm (V.last A.up.up)).up
    let r := RV.view (V.last A.up.up.up)
    exact (w.eq (cylD r n.up.up)).and (seenD x a.up.up.up.up j.up.up n.up.up r)
  exact (stretchD c j.s).le (stretchD (Num.const _) n)

theorem sectionD (x : Real M) : Region M (MartinLof x) := by
  intro Γ A r u
  apply D.congr (p:=fun z => Random x (r z)) _ (fun _ => (random_iff _ _).symm)
  apply D.allN
  let e := Num.norm (V.last A)
  apply D.imp (testD x e)
  apply D.exN
  let j := Num.norm (V.last A.up)
  apply D.neg
  apply D.congr (p:=fun z => ∃ n, Seen x (asN M z.1.2) (asN M z.2) n (r z.1.1))
    _ (fun _ => (seen_iff _ _ _ _).symm)
  apply D.exN
  exact seenD x e.up.up j.up (Num.norm (V.last _)) u.up.up.up

def Pool (x : Real M) (b e n : N M) (r : Real M) :=
  Test x e ∧ Seen x e (plus b e) n r

theorem poolD (x : Real M) (b : N M) (p : Num A i) (q : Num A j) (r : RV A y) :
    D A (fun z => Pool x b (i z) (j z) (y z)) :=
  (testD x p).and (seenD x p ((Num.const b).add p) q r)

theorem cover (x : Real M) (b : N M) :
    ∃ U, Cap U b 1 ∧ ∀ r, ¬ MartinLof x r → OpenAt U 0 r := by
  let P (w : N M) := ∃ e, e < lo w ∧ Pool x b e (lo w) (sample w)
  let w := (Num.norm (V.root M)).hi
  let e := Num.norm (V.last (base M))
  obtain ⟨U,g⟩ := mark_set (fun _ => P) (by
    apply D.exN; exact (e.lt w.lo.up).and (poolD x b e w.lo.up (sampleD w.up)))
  refine ⟨U,fun n => ?_,fun r h => ?_⟩
  · let F := fun i => slice (Pool x b i n) n
    have seq : SeqDef M F := by
      intro Γ A i j p q
      apply D.exR
      let r := RV.view (V.last A)
      exact (q.up.eq (cylD r (Num.const _))).and (poolD x b p.up (Num.const _) r)
    have sub : ∀ i w, F i w → Level n w := fun _ _ ⟨a,v,_⟩ => ⟨a,v⟩
    have each (i : N M) : stretch (count (F i)) (plus b (S i)) ≤ pow n := by
      by_cases p : Test x i
      · rw [ps]
        exact ll (stretch_mono _ ((finite_level (seq.row i) (sub i)).subset
          (size_card (seenR x i (plus b i) n) n)
          (fun _ ⟨a,q,_,v⟩ => ⟨a,q,v⟩))) (p _ _)
      have z := (Card.zero (P:=F i) (fun _ ⟨_,_,v,_⟩ => p v)).value
      rw [z,zero_stretch]; exact zle _
    have incl : ∀ w, Hit U 0 n w → Rows F n w := by
      rintro _ ⟨r,rfl,v,l,t,h⟩
      obtain ⟨i,q,p,s⟩ := (g _ _).mp t
      exact ⟨i,tll q l,r,rfl,p,seen_mono l (seenL _ _ _ _ _ _ ((sample_mem v).same h) s)⟩
    exact ll (stretch_mono _ ((hit_count U 0 n).subset (rows_card seq sub n) incl))
      (geom_sum seq sub each n)
  have y := mt (random_iff x r).mpr h
  obtain ⟨i,d⟩ := Classical.not_forall.mp y
  have p : Test x i := not_not.mp fun l => d fun e => (l e).elim
  have m : LevelOpen x i (plus b i) r := not_not.mp fun l => d fun _ => ⟨_,l⟩
  obtain ⟨n,t⟩ := (seen_iff _ _ _ _).mp m
  let k := plus (S i) n
  refine ⟨Cyl r k,(g _ _).mpr ⟨i,?_,p,?_⟩,own _ _⟩
  · rw [Cyl,lo_tab]; exact tll (next i) (leP _ _)
  rw [Cyl,lo_tab]
  exact seenL _ _ _ _ r _ (agreeCyl (sample_mem (Cyl r k))) (seen_mono (leQ _ _) t)

end Oracle

theorem internal_conull (x : Real M) :
    ∃ F : M.obj, M.sub F (M.power M.omega) ∧
      (∀ r : Real M, M.mem r.v F ↔ ¬MartinLof x r) ∧ FairNull M F := by
  obtain ⟨F,v⟩ := sep (M.power M.omega) ((Oracle.sectionD x (RV.view (V.root _))).neg)
  have e (r : Real M) : M.mem r.v F ↔ ¬MartinLof x r := by
    rw [v,view_eq,and_iff_right ((M.power_spec _ _).mpr r.sub)]
  refine ⟨F,fun _ h => ((v _).mp h).1,e,fun j => ?_⟩
  obtain ⟨U,h,c⟩ := Oracle.cover x (S j)
  exact ⟨U,h,fun r g => c r ((e r).mp g)⟩

end IU8114
