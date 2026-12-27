import IU873Window
/-! The finite preimage and its one-bit subevent have computable cylinder
masses relative to b joined with the observed output prefix. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU873.Machine
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 6500000
set_option maxRecDepth 4800
variable {o : Fn M} {a b c d e f g : Fn M}
variable {Γ : Type u} {A : Ctx M Γ} {i j k t v w : Γ → N M} {x : Γ → Real M}


variable {z y : N M → Real M}

theorem accepts_check (q : Query o (fun t => bit (z t))) (p : Computes o a)
    (i : Computes o b) (r : Computes o c) :
    Check o (fun t => accepts (z t) (a t) (b t) (c t)) :=
  (Check.lt p.right p.left.left).and ((query_valid q p.left r p.left.left).and
    (Check.lt i (r.look p.right).left))

theorem check_found (q : Query o (fun t => bit (z t))) (p : Computes o a)
    (i : Computes o b) (v : Computes o c) (m : Computes o d) :
    Check o (fun t => Found (z t) (a t) (b t) (c t) (d t)) := by
  unfold Found IU823FO.Machine.Smallest tag
  apply Check.bex m
  let j := i.ap Computes.ident.left
  let k := p.ap Computes.ident.left
  apply Check.and
  · apply Check.and (accepts_check q.up k j Computes.ident.right)
    apply Check.all Computes.ident.right
    exact (accepts_check q.up.up (k.ap Computes.ident.left)
      (j.ap Computes.ident.left) Computes.ident.right).neg
  exact Check.eq ((Computes.ident.right.look k.right).look j).bool (v.ap Computes.ident.left)

theorem check_matches {B Y : Real M} (u : Computes o (bit B)) (v : Computes o (bit Y))
    (p τ : N M) (n : Computes o a) (m : Computes o b) (q : Query o (fun t => bit (z t))) :
    Check o (fun t => matchesAt B Y p τ (a t) (b t) (z t)) := by
  unfold matchesAt InCyl
  apply Check.and (Check.le (Computes.kon _) m)
  apply Check.and
  · apply Check.all (Computes.kon _)
    exact Check.eq q (((Computes.kon τ).look Computes.ident.right).bool)
  apply Check.all n
  exact check_found (query_join B q.up u) (Computes.kon p) Computes.ident.right
    (v.ap Computes.ident.right) (m.ap Computes.ident.left)

def OneBit (r : Real M) (i : N M) := bit r i = 1

def yes (B Y : Real M) (p τ n m i : N M) (a : Real M) :=
  matchesAt B Y p τ n m a ∧ i < m ∧ OneBit a i

theorem yesL (B Y : Real M) (p τ n m i : N M) : Local m (yes B Y p τ n m i) := by
  rintro x y l ⟨t,b,h⟩
  exact ⟨matchesL _ _ _ _ _ _ _ _ l t,b,(l _ b).symm.trans h⟩

theorem yesR (B Y : Real M) (p τ n m i : N M) : Region M (yes B Y p τ n m i) :=
  fun t => (matchesD _ _ _ _ _ (Num.const _) t).and
    (((Num.const _).lt (Num.const _)).and ((bitD t (Num.const _)).eq (Num.const _)))

theorem uniform_size {P : N M → Real M → Prop} (n : Computes o a)
    (l : ∀ t, Local (a t) (P t))
    (u : Check o (fun t => P (lo t) (unword (hi t)))) :
    Computes o (fun t => size (P t) (a t)) := by
  apply count_le_loop (P:=fun t => slice (P t) (a t)) (f:=fun t => limitWord (a t))
  · have c : Computes o (fun i => Cyl (unword (hi i)) (a (lo i))) :=
      Computes.tab (r:=fun i => bit (unword (hi i))) (n.ap Computes.ident.left)
        (query_word Computes.ident.right)
    apply ((Check.eq Computes.ident.right c).and u).congr
    intro i
    refine ⟨fun t => ⟨_,t.1,t.2⟩,?_⟩
    rintro ⟨x,e,s⟩
    have d := cyl_unword (n:=a (lo i)) (w:=hi i) ⟨x,e⟩
    exact ⟨d.symm,l _ _ _ (cyl_same.mp (e.symm.trans d.symm)) s⟩
  · exact (Computes.tab (r:=fun _ _ => 1) n (Computes.kon 1)).succ
  · rintro _ _ ⟨x,rfl,_⟩;exact word_bound _ x

def totalCount (B Y : Real M) (p τ n m : N M) := size (matchesAt B Y p τ n m) m
def yesCount (B Y : Real M) (p τ n m i : N M) := size (yes B Y p τ n m i) m

theorem comp_total (B Y : Real M) (p τ : N M) (n : Computes (bit (join B Y)) a)
    (m : Computes (bit (join B Y)) b) :
    Computes (bit (join B Y)) (fun t => totalCount B Y p τ (a t) (b t)) :=
  uniform_size (P:=fun i => matchesAt B Y p τ (a i) (b i)) m (fun _ => matchesL _ _ _ _ _ _)
    (check_matches (join_l B Y) (join_r B Y) p τ (n.ap Computes.ident.left)
      (m.ap Computes.ident.left) (query_word Computes.ident.right))

theorem comp_yes (B Y : Real M) (p τ : N M) (n : Computes (bit (join B Y)) a)
    (m : Computes (bit (join B Y)) b) (i : Computes (bit (join B Y)) c) :
    Computes (bit (join B Y)) (fun t => yesCount B Y p τ (a t) (b t) (c t)) := by
  apply uniform_size (P:=fun t => yes B Y p τ (a t) (b t) (c t)) m
    (fun _ => yesL _ _ _ _ _ _ _)
  let v := i.ap Computes.ident.left
  exact (check_matches (join_l B Y) (join_r B Y) p τ (n.ap Computes.ident.left)
    (m.ap Computes.ident.left) (query_word Computes.ident.right)).and
    ((Check.lt v (m.ap Computes.ident.left)).and
      (Check.eq ((query_word Computes.ident.right).call Computes.ident v) (Computes.kon 1)))

end IU873.Machine
