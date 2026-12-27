import IU222Compression
/- Subdivide an open code into countably many tests of finite depth.
A near-optimal stage bounds the tail at the next payment precision. The
chosen depths can decrease. In that case the next difference is empty.
Use internal AD choice to inject the successful words of each test into
its available payment suffixes. -/
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Dyadic
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y : Γ → Real M} {i j : Γ → N M}
variable {I J U e : M.obj}

variable {B : Real M} {k : N M}

def length (k : N M) (d : Fn M) (i : N M) := plus (S (plus k i)) (d i)

def chunk (B : Real M) (k : N M) (d : Fn M) (i : N M) (x : Real M) :=
  stage B (S k) (length k d i) x ∧
    (i = 0 ∨ ¬stage B (S k) (length k d (pred i)) x)

theorem lengthD {d : Fn M} (a : Inside d) (k : N M) (p : Num A i) :
    Num A (fun t => length k d (i t)) :=
  ((Num.const _).add p).s.add ((FnV.fixed a).call p)

theorem chunkD {d : Fn M} (a : Inside d) (B : Real M) (k : N M) :
    ChoiceDef M (chunk B k d) := by
  intro Γ A i x u v
  exact (stageD (RV.const _) (Num.const _) (lengthD a _ u) v).and
    ((u.eq (Num.const _)).or (stageD (RV.const _) (Num.const _) (lengthD a _ u.pred) v).neg)

theorem chunk_same {d : Fn M} (s : SitesOnly I e B) {i : N M} {x y : Real M}
    (h : Same I e x y (length k d i)) (t : chunk B k d i x) : chunk B k d i y := by
  refine ⟨s _ _ _ _ h t.1,t.2.imp_right ?_⟩
  intro a b
  rcases total (length k d (pred i)) (length k d i) with q|q
  · exact a (s _ _ y x (fun j u r => (h _ (tll u q) r).symm) b)
  exact a (stage_mono (.inr q) _ t.1)

theorem chunk_cover {d : Fn M} (a : Inside d) (k : N M) {x : Real M}
    (h : OpenAt B (S k) x) : ∃ i, chunk B k d i x := by
  obtain ⟨n,p⟩ := (covered _ _ _).mp h
  obtain ⟨i,v,l⟩ := Machine.least (P:=fun i => stage B (S k) (length k d i) x)
    (stageD (RV.const _) (Num.const _) (lengthD a _ (Num.norm (V.root _))) (RV.const _))
    ⟨n,stage_mono (ll (leQ k n) (ll (.inr (next _)) (leP _ _))) x p⟩
  refine ⟨i,v,?_⟩
  rcases casesN i with rfl|⟨i,rfl⟩
  · exact .inl rfl
  exact .inr (by rw [pred_s]; exact l i (next _))

theorem chunk_sizes (h : Small B) (k : N M) :
    ∃ d : Fn M, Inside d ∧ ∀ i,
      size (chunk B k d i) (length k d i) ≤ pow (d i) := by
  let T := fun i => NearStage B (S k) (S (plus k (S i)))
  have t : SeqDef M T := fun i j =>
    nearD (RV.const _) (Num.const _) ((Num.const _).add i.s).s j
  let d := fun i => minim (T i)
  have a : Inside d := graph_exists (minD (P:=fun v => T (asN M v))
    (t (Num.norm (V.root _)).up (Num.norm (V.last _))))
  have near (i) : T i (length k d i) := by
    obtain ⟨b,u,v⟩ := (min_spec (SeqDef.row t i) (near_stage _ _ _)).1
    exact ⟨b,reaches_later u (leQ _ _),v⟩
  have reg (i) : Region M (chunk B k d i) := fun x => chunkD a _ _ (Num.const _) x
  refine ⟨d,a,fun i => ?_⟩
  apply cancel_stretch (n:=S (plus k i))
  rw [scaled_pow,pow,← stretch_assoc]
  change _ ≤ pow (length k d i)
  rcases casesN i with rfl|⟨i,rfl⟩
  · rw [p0]
    exact ll (stretch_mono _ (size_mono (reg _) (stageR B (S k) (length k d 0)) _
      (fun _ => And.left))) ((small_iff _).mp h _ _)
  rcases total (length k d i) (length k d (S i)) with q|q
  · apply ll _ (near_tail (near i) q)
    exact stretch_mono _ (size_mono (reg _) (tailR _ _ _ _) _
      (fun _ r => ⟨r.1,by simpa only [pred_s] using r.2.resolve_left (fun p => lt0 i (p ▸ next i))⟩))
  have empty : ∀ w, ¬slice (chunk B k d (S i)) (length k d (S i)) w := by
    rintro _ ⟨x,_,v,r|r⟩
    · exact lt0 i (r ▸ next i)
    rw [pred_s] at r
    exact r (stage_mono (.inr q) _ v)
  rw [size,(Card.zero empty).value,zero_stretch]
  exact zle _

def wins (B : Real M) (k : N M) (d : Fn M) (i : N M) :=
  slice (chunk B k d i) (length k d i)

theorem winsD {d : Fn M} (a : Inside d) (B : Real M) (k : N M) :
    SeqDef M (wins B k d) := by
  intro Γ A i j p q
  apply D.exR
  let v := RV.view (V.last A)
  exact (q.up.eq (cylD v (lengthD a _ p.up))).and (chunkD a _ _ p.up v)

theorem payments (ad : AD M) (h : Small B) (k : N M) :
    ∃ (d : Fn M) (g : M.obj), Inside d ∧ ∀ i,
      Injection (wins B k d i) (Level (d i)) (IU821FO.row M g i) := by
  obtain ⟨d,a,r⟩ := chunk_sizes h k
  have v (i) : Region M (chunk B k d i) := fun x => chunkD a _ _ (Num.const _) x
  obtain ⟨g,u⟩ := uniform (B:=fun _ => True) (Q:=fun i => Level (d i))
    ad (fun t => (t.eq t).congr (fun _ => iff_of_true rfl trivial))
    (winsD a B k) (fun i j => levelD ((FnV.fixed a).call i) j)
    (fun i _ => (embeds_iff (size_card (v i) _) (level_count _)).mpr (r i))
  exact ⟨d,g,a,fun i => u i trivial⟩

end IU222FO.Dyadic
