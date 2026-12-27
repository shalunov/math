import IU13BWLabels

/-! Every extension subset of a checked set has a ground name whose
labels are from the same bounded ordinal as the recoded order. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}

def Rows (M : ZFCModel.{0}) (X b B : M.obj) :=
  ∀ t, M.mem t B → ∃ x i, M.mem x X ∧ M.mem i b ∧ t = M.ordered x i

def Read (A : Presentation P) {G : Set M.obj} (g : Generic P G)
    (T : (extension A g).obj) (B x : M.obj) :=
  ∃ i, (extension A g).mem i T ∧ (extension A g).atPair (check A g B) (check A g x) i

theorem read_iff {T : (extension A g).obj} (tf : LabelFilter A g f T) (B x : M.obj) :
    Read A g T B x ↔ ∃ p ∈ G, M.atPair B x (M.app f p) := by
  constructor
  · rintro ⟨i,u,h⟩
    obtain ⟨p,hp,rfl⟩ := (tf i).mp u
    exact ⟨p,hp,((base A g).graph _ _ _).mp h⟩
  · rintro ⟨p,hp,h⟩
    exact ⟨_,(tf _).mpr ⟨p,hp,rfl⟩,((base A g).graph _ _ _).mpr h⟩

theorem name_rows (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier)
    {T : (extension A g).obj} (tf : LabelFilter A g f T)
    (X : M.obj) (U : (extension A g).obj) :
    ∃ B, Rows M X b B ∧ ∀ x, M.mem x X →
      ((extension A g).mem (check A g x) U ↔ Read A g T B x) := by
  obtain ⟨I,prod⟩ := M.cartesian X A.carrier
  obtain ⟨Z,hZ,t⟩ := subset_name A g (base A g) (fun _ => rfl) prod U
  obtain ⟨B,r⟩ := M.relate X b (push Z (M.env f))
    (fun s => ∃ p, M.atPair (s 2) (s 0) p ∧ M.atPair (s 3) p (s 1)) (by int16410)
  change M.Rel X b B (fun x i => ∃ p, M.atPair Z x p ∧ M.atPair f p i) at r
  refine ⟨B,r.1,fun x hx => (t _ hx).trans ?_⟩
  rw [read_iff A g tf]
  apply exists_congr
  intro p
  apply and_congr_right
  intro hp
  have v := (A.valid _).mpr (g.valid _ hp)
  rw [r.2 _ _ hx (m.2 _ v).1]
  constructor
  · exact fun h => ⟨p,h,(m.2 _ v).2⟩
  · rintro ⟨q,u,z⟩
    obtain rfl := inj _ _ (pair_domain m z).1 v (map_at m z)
    exact u

theorem rows_below {a : M.obj} (v : levels M δ H) (i : M.InfiniteCard δ)
    (ha : M.mem a δ) (hb : M.mem b δ) :
    ∃ c, M.mem c δ ∧ ∀ R, Rows M (M.app H a) b R → M.mem R (M.app H c) := by
  obtain ⟨d,hd,s,t⟩ := max_index i.1.1 ha hb
  obtain ⟨e,he,de⟩ := larger i hd
  obtain ⟨k,hk,ek⟩ := larger i he
  obtain ⟨c,hc,kc⟩ := larger i hk
  refine ⟨c,hc,fun _ r => (v.2 _ (below_top hc) _).mpr ⟨k,kc,?_⟩⟩
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := r _ hz
  have xd : M.mem x (M.app H d) := by
    obtain ⟨u,hu,p⟩ := (v.2 _ (below_top ha) _).mp hx
    exact (v.2 _ (below_top hd) _).mpr ⟨_,s _ hu,p⟩
  exact Emb.ordered_at v (below_top he) (below_top hk) de ek xd
    (v.ordinals i.1.1 (below_top hd) _ (t _ hy))

theorem rows_top (v : levels M δ H) (i : M.InfiniteCard δ)
    (hb : M.mem b δ) (r : Rows M (M.app H δ) b B) : M.sub B (M.app H δ) := by
  intro z hz
  obtain ⟨x,y,hx,hy,rfl⟩ := r _ hz
  obtain ⟨a,ha,p⟩ := (v.2 _ (at_top _ _) x).mp hx
  obtain ⟨d,hd,s,t⟩ := max_index i.1.1 ha hb
  obtain ⟨e,he,de⟩ := larger i hd
  obtain ⟨k,hk,ek⟩ := larger i he
  have xd : M.mem x (M.app H e) := by
    rcases i.1.1.2.2 _ _ ha hd with eq|lt|gt
    · exact (v.2 _ (below_top he) _).mpr ⟨_,eq.symm ▸ de,p⟩
    · exact (v.2 _ (below_top he) _).mpr ⟨_,i.1.1.2.1 _ he _ de _ lt,p⟩
    · exact (not_self M _ (s _ gt)).elim
  exact Emb.ordered_at v (below_top hk) (at_top _ _) ek hk xd
    (v.ordinals i.1.1 (below_top he) _ (i.1.1.2.1 _ he _ de _ (t _ hy)))

end IU13B1.SmallNames
