import IU883Limits
open IU16410 IU823FO IU823FO.Machine IU882 Classical
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
universe u
namespace IU883.Global
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {i j k l : Γ → N M} {a b : Γ → Real M} {f g : Γ → M.obj}
variable {x y z w : Real M} {p n m r s t : N M} {F G : M.obj}

def muTag (M : Model.{u}) : N M := S (S (S (S (S 1))))
def Roots (F : M.obj) (r : N M) :=
  ∀ j, r = cp (muTag M) j → ∀ i : N M, ∃ t, Smallest (fun b => entry M F j (cp i b) = 0) t

theorem pairEq (a b c d : N M) : cp a b = cp c d ↔ a = c ∧ b = d :=
  ⟨cp_inj,by rintro ⟨rfl,rfl⟩; rfl⟩

theorem search_spec {j : N M} {u : Fn M}
    (h : Row (bit x) F n r u) (e : r = cp (muTag M) j) :
    j < n ∧ ∀ i, Smallest (fun b => entry M F j (cp i b) = 0) (u i) := by
  rcases h with ⟨rfl,_⟩|⟨rfl,_⟩|⟨a,rfl,_⟩|
    ⟨k,hk,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,g⟩⟩|
    ⟨k,l,_,_,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨k,l,b,_,_,_,rfl,_⟩ <;>
    simp only [pairEq,muTag,oneS,succEq,sn,Ne.symm (sn _),false_and,true_and] at e
  subst j
  exact ⟨hk,g⟩

theorem row_roots {u : Fn M} (h : Row (bit x) F n r u) : Roots F r :=
  fun _ e i => ⟨_,(search_spec h e).2 i⟩

theorem continuous_seek {j : N M} (h : Fixed x p F j) (i : N M)
    (v : ∃ t, Smallest (fun b => entry M F j (cp i b) = 0) t) :
    Near x p (fun _ G => seek (entry M G j) i = seek (entry M F j) i) := by
  obtain ⟨t,r⟩ := v
  have eq {H : M.obj} (g : Smallest (fun b => entry M H j (cp i b) = 0) t) :
      seek (entry M H j) i = t :=
    pick_spec (p:=Smallest fun b => entry M H j (cp i b) = 0) g (fun _ d => d.eq g)
  apply (held_all h i (S t)).change
  intro y G _ e
  rw [eq r]
  apply eq
  refine ⟨(e _ (next _)).trans r.1,fun k l t' => r.2 k l ?_⟩
  exact (e k (trans l (next _))).symm.trans t'

/-- Relative continuity of an instruction whose predecessor cells have
stabilized. Its least searches must be genuine terminating searches. -/
theorem op_limit {B : M.obj} {u : Fn M} (syn : Row (bit z) B n r u)
    (pr : Prior x p F n) (roots : Roots F r) (i : N M) :
    Near x p (fun y G => op y G r i = op x F r i) := by
  rcases syn with ⟨rfl,_⟩|⟨rfl,_⟩|⟨a,rfl,_⟩|
    ⟨j,hj,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨j,k,l,hj,hk,hl,rfl,_⟩ <;>
    simp only [op,lo_cp,hi_cp,oneS,succEq,sn,ite_true,ite_false]
  · exact ⟨S i,fun _ _ l _ => (l i (next _)).symm⟩
  · exact ⟨0,fun _ _ _ _ => trivial⟩
  · exact ⟨0,fun _ _ _ _ => trivial⟩
  · exact pr j hj i
  · exact Near.change (pr j hj i) (fun _ _ _ e => congrArg lo e)
  · exact Near.change (pr j hj i) (fun _ _ _ e => congrArg hi e)
  · exact continuous_seek (pr j hj) _ (roots j rfl i)
  · apply Near.change (Near.both (pr k hk i) (pr j hj (entry M F k i)))
    intro y G _ e; rw [e.1,e.2]
  · apply Near.change (Near.both (pr j hj i) (pr k hk i))
    intro y G _ e; rw [e.1,e.2]
  · exact held_cycle (pr j hj) (pr k hk) i (hi i)
  · apply Near.change (Near.both (pr j hj i) (Near.both (pr k hk i) (pr l hl i)))
    intro y G _ e; rw [e.1,e.2.1,e.2.2]

theorem row_to_fixed (h : n < lo (lo p)) (e : Row (bit x) F n (look (lo p) n) (entry M F n))
    (pr : Prior x p F n) : Fixed x p F n := by
  intro i
  apply (op_limit e pr (row_roots e) i).change
  intro y G g v
  rw [row_op (g.2.1 _ h).2,row_op e]
  exact v

theorem run_fixed (h : Run x p F) (n : N M) (hn : n < lo (lo p)) : Fixed x p F n := by
  have aux (k : N M) : ∀ i, i < k → i < lo (lo p) → Fixed x p F i := by
    apply D.ind (r:=fun k => ∀ i, i < k → i < lo (lo p) → Fixed x p F i) _ _ _ k
    · apply D.allN; apply D.imp; · fo
      apply D.imp; · fo
      exact fixed_d _ _ _ (Num.norm (V.last _))
    · exact fun i l => (lt0 i l).elim
    · intro j ih i l r
      exact row_to_fixed r (h.2.1 _ r).2
        (fun t s => ih t (tll s (ltS.mp l)) (trans s r))
  exact aux _ n hn hn


theorem syntactic {B : M.obj} {u : Fn M} (syn : Row (bit z) B n r u)
    (roots : Roots F r) : Row (bit x) F n r (op x F r) := by
  rcases syn with ⟨rfl,_⟩|⟨rfl,_⟩|⟨a,rfl,_⟩|
    ⟨j,hj,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|
    ⟨j,k,hj,hk,⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩⟩|⟨j,k,l,hj,hk,hl,rfl,_⟩ <;>
    simp only [op,lo_cp,hi_cp,oneS,succEq,sn,ite_true,ite_false]
  · exact .inl ⟨rfl,rfl⟩
  · exact .inr (.inl ⟨rfl,rfl⟩)
  · exact .inr (.inr (.inl ⟨a,rfl,rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨j,hj,.inl ⟨rfl,rfl⟩⟩)))
  · exact .inr (.inr (.inr (.inl ⟨j,hj,.inr (.inl ⟨rfl,rfl⟩)⟩)))
  · exact .inr (.inr (.inr (.inl ⟨j,hj,.inr (.inr (.inl ⟨rfl,rfl⟩))⟩)))
  · refine .inr (.inr (.inr (.inl ⟨j,hj,.inr (.inr (.inr ⟨rfl,?_⟩))⟩)))
    intro i
    obtain ⟨t,a⟩ := roots j rfl i
    have e : seek (entry M F j) i = t :=
      pick_spec (p:=Smallest fun b => entry M F j (cp i b) = 0) a (fun _ d => d.eq a)
    rw [e]
    exact a
  · exact .inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inl ⟨rfl,rfl⟩⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inr (.inl ⟨rfl,rfl⟩)⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨j,k,hj,hk,.inr (.inr ⟨rfl,rfl⟩)⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨j,k,l,hj,hk,hl,rfl,rfl⟩))))

theorem roots_closed (a : Approached x p) (h : n < lo (lo p))
    (pr : Prior x p F (lo (lo p))) : Roots F (look (lo p) n) := by
  intro j e i
  obtain ⟨z,B,_,b⟩ := a 0
  have l := (search_spec (b.2.1 n h).2 e).1
  let t := entry M F n i
  have v := held_all (pr _ (trans l h)) i (S t)
  obtain ⟨y,G,g,u,r⟩ := (Near.both (pr n h i) v).get a
  have k := (search_spec (g.2.1 n h).2 e).2 i
  change entry M G n i = t at u
  rw [u] at k
  exact ⟨t,(r _ (next _)).symm.trans k.1,fun j' h' q =>
    k.2 _ h' ((r j' (trans h' (next _))).trans q)⟩

theorem fixed_to_row (a : Approached x p) (h : n < lo (lo p))
    (pr : Prior x p F (lo (lo p))) :
    Row (bit x) F n (look (lo p) n) (entry M F n) := by
  obtain ⟨z,B,_,b⟩ := a 0
  have syn := (b.2.1 n h).2
  have r := roots_closed a h pr
  have eq : entry M F n = op x F (look (lo p) n) := by
    funext i
    have v := op_limit syn (fun j l => pr j (trans l h)) r i
    obtain ⟨y,G,g,u,e⟩ := (Near.both (pr n h i) v).get a
    rw [row_op (g.2.1 _ h).2] at u
    exact u.symm.trans e
  rw [eq]
  exact syntactic syn r

end IU883.Global
