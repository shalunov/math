import IU13BWHistory

/-! Compare decoding using a graph correct through l with Y, on every
object which has a name at level l. This includes new objects. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

variable {W d : M.obj}

theorem decode_checked (v : levels M δ V) (o : M.Ordinal δ) (ld : M.mem l δ)
    (od : M.Ordinal d) (lt : M.mem l d)
    (w : ∀ i S, M.mem i (M.succ l) → (M.atPair W i S ↔ S = M.app V i))
    (cover : Covers (extension A g) T (check A g (M.app V l)) Z)
    (names : ∀ x, M.mem x (M.app V l) →
      ((∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y) ↔
        Read A g T B x)) :
    ∀ y, (extension A g).mem y Z →
      (Decode (extension A g) T (check A g W) (check A g B) (check A g d) y ↔
        (extension A g).mem y Y) := by
  let E := extension A g
  let e := base A g
  refine decode_on (ord_image e od) ((e.mem _ _).mpr lt)
    ((e.graph _ _ _).mpr ((w _ _ (at_top _ _)).mpr rfl)) ?_ cover ?_
  · intro i S h p
    have low : ∃ a, M.mem a (M.succ l) ∧ e.j a = i := by
      rcases (E.mem_succ _ _).mp h with hi|rfl
      · obtain ⟨a,m,rfl⟩ := (e.members _ _).mp hi
        exact ⟨a,below_top m,rfl⟩
      · exact ⟨_,at_top _ _,rfl⟩
    obtain ⟨a,ha,rfl⟩ := low
    have s : E.mem S (e.j (M.sUnion (M.sUnion W))) := by
      rw [e.members]
      have u := second p
      obtain ⟨Q,hQ,r⟩ := (E.laws.union_spec _ _).mp u
      obtain ⟨R,b,c⟩ := (E.laws.union_spec _ _).mp hQ
      obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp b
      obtain ⟨y,hy,rfl⟩ := (e.members _ _).mp c
      obtain ⟨m,hm,rfl⟩ := (e.members _ _).mp r
      exact ⟨m,(M.laws.union_spec _ _).mpr ⟨y,(M.laws.union_spec _ _).mpr ⟨x,hx,hy⟩,hm⟩,rfl⟩
    obtain ⟨s,_,rfl⟩ := (e.members _ _).mp s
    rw [(w _ _ ha).mp ((e.graph _ _ _).mp p)]
    apply sub_image e
    rcases (M.mem_succ _ _).mp ha with k|rfl
    · exact v.mono o (below_top ld) k
    · exact fun _ x => x
  · intro u hu y hy
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp hu
    refine Iff.trans ?_ (names x hx)
    exact ⟨fun h => ⟨y,h,hy⟩,fun ⟨_,h,t⟩ => (t.unique hy) ▸ h⟩

theorem image_decode (v : levels M δ V) (o : M.Ordinal θ) (r : room M δ θ)
    (h : levels M θ H) (n : M.isTrans N) (e : Elementary M (M.app H θ) N j)
    (ld : M.mem l δ) (incl : M.sub (M.app V l) N)
    (cover : Covers (extension A g) T (check A g (M.app V l)) Z)
    (names : ∀ x, M.mem x (M.app V l) →
      ((∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y) ↔
        Read A g T (M.app j B) x)) :
    ∃ S, (∀ y, (extension A g).mem y S ↔ Decode (extension A g) T
      (check A g (M.app j V)) (check A g (M.app j B)) (check A g (M.app j δ)) y) ∧
      ∀ y, (extension A g).mem y Z → ((extension A g).mem y S ↔ (extension A g).mem y Y) := by
  have dθ := r.first o
  have d' := h.ordinals o (at_top _ _) _ dθ
  have d₀ := ord_mem o dθ
  have dj := e.map_ordinal n d' d₀
  have sub := e.ordinal_sub_image (h.trans o (at_top _ _)) n d' d₀
  obtain ⟨S,p⟩ := internal_decode (extension A g) T
    (check A g (M.app j V)) (check A g (M.app j B)) (check A g (M.app j δ))
  refine ⟨S,p,fun y hy => (p y).trans
    (decode_checked A g v d₀ ld dj (sub _ ld) ?_ cover names y hy)⟩
  rw [← h.agree v o (below_top dθ) (below_top ld)] at incl
  intro i U hi
  have e' : M.mem i (M.succ δ) :=
    ((M.mem_succ _ _).mp hi).elim (fun t => below_top (d₀.1 _ ld _ t))
      (fun t => t.symm ▸ below_top ld)
  rw [← h.agree v o (below_top dθ) e']
  exact e.image_levels_iff_le o dθ v h n (r.graph_mem o h v) ld incl hi

end IU13B1.SmallNames
