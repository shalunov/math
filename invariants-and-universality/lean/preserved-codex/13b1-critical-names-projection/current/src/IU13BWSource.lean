import IU13BWPredicates

/-! The source interpretation of a ground name table is exactly the
supplied extension predicate on V_delta. -/
namespace IU13B1.SmallNames
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
open IU13B1.Large IU11121.Forcing IU11121.Extension
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (A : Presentation P) {G : Set M.obj} (g : Generic P G)
  {δ θ V H κ l b f L R D N B j : M.obj}
open IU13B1.Large.Emb.Eval
variable {T U Y Z : (extension A g).obj}

theorem earlier {E : ZFCModel.{0}} {k F y : E.obj}
    (i : E.InfiniteCard k) (w : levels E k F) (u : E.mem y (E.app F k)) :
    ∃ a, E.mem a k ∧ E.mem y (E.app F a) := by
  obtain ⟨b,hb,s⟩ := (w.2 _ (at_top _ _) _).mp u
  obtain ⟨a,ha,t⟩ := larger i hb
  exact ⟨a,ha,(w.2 _ (below_top ha) _).mpr ⟨_,t,s⟩⟩

theorem old_table {a : M.obj} {S : (extension A g).obj}
    (v : levels M δ V) 
    (t : (extension A g).atPair (check A g V) (check A g a) S) :
    check A g (M.app V a) = S := by
  obtain ⟨_,m⟩ := v.1
  obtain ⟨p,hp,e⟩ := (old_members A g _ _).mp t
  obtain ⟨i,_,rfl⟩ := m.1 _ hp
  rw [old_ordered] at e
  obtain ⟨u,w⟩ := ordered_inj (M := extension A g) e
  rw [← check_injective A g u,w]

theorem source_decode (h : Inaccessible M δ) (v : levels M δ V)
    (m : M.Map f A.carrier b) (inj : M.InjOn f A.carrier) (d : M.mem b δ)
    (tf : LabelFilter A g f T)
    {K : (extension A g).obj} (w : levels (extension A g) (check A g δ) K)
    (sub : (extension A g).sub Y ((extension A g).app K (check A g δ)))
    (names : ∀ x, M.mem x (M.app V δ) →
      ((∃ y, (extension A g).mem y Y ∧ Value (extension A g) T (check A g x) y) ↔
        Read A g T B x)) :
    ∀ y, (extension A g).mem y Y ↔
      Decode (extension A g) T (check A g V) (check A g B) (check A g δ) y := by
  let E := extension A g
  let e := base A g
  have ins := inaccessible_upward A g h ⟨b,d,f,m,inj⟩
  have inf : E.InfiniteCard (e.j δ) := ⟨ins.1,.inr ins.2.1⟩
  intro y
  constructor
  · intro hy
    obtain ⟨a,ha,u⟩ := earlier inf w (sub _ hy)
    obtain ⟨c,hc,l⟩ := bounded_names A g h v m inj d tf w a ha
    refine (decode_checked A g v h.1.1 hc h.1.1 hc ?_ l
      (B := B) (Y := Y) (W := V)
      (fun x hx => names x (v.mono h.1.1 (at_top _ _) hc _ hx)) y u).mpr hy
    obtain ⟨_,map⟩ := v.1
    intro i S hi
    have id : M.mem i δ := ((M.mem_succ _ _).mp hi).elim
      (fun s => h.1.1.1 _ hc _ s) (fun s => s.symm ▸ hc)
    exact ⟨fun k => (map_at map k).symm,fun t => t.symm ▸ (map.2 i (below_top id)).2⟩
  · rintro ⟨a,S,u,ad,r,t,val,child,_⟩
    obtain ⟨i,hi,rfl⟩ := (e.members _ _).mp ad
    obtain rfl := old_table A g v r
    obtain ⟨x,hx,rfl⟩ := (e.members _ _).mp t
    obtain ⟨z,hz,p⟩ := (names _ (v.mono h.1.1 (at_top _ _) hi _ hx)).mpr child
    exact (p.unique val) ▸ hz

end IU13B1.SmallNames
