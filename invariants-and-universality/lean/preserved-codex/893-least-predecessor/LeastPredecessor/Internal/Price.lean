import LeastPredecessor.Internal.Bounded
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace LeastPredecessor.Internal
open Classical Computes RR.Internal FirstJump.Minima.Internal
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {Γ : Type u} {C : Ctx M Γ} {o a b c f : Fn M}
variable {x y A B U V W r s K G : Real M} {i j k l n m d w v h t q : N M}
open IU8114.Finite

theorem sample_agrees (r : Real M) (n : N M) : Agree r (sample (Cyl r n)) n :=
  agreeCyl (sample_mem _)

theorem checked_region {P : Real M → Prop} (l : Local n P)
    (h : Check (bit B) (fun i => P (sample i))) : Region M P := by
  intro Γ A x a
  apply (h.localPred (cylD a (Num.const n))).congr
  exact fun _ => ⟨l _ _ (flip (sample_agrees _ _)),l _ _ (sample_agrees _ _)⟩

theorem sizePC {P : N M → Real M → Prop} (u : Computes (bit B) a)
    (l : ∀ i, Local (a i) (P i))
    (h : Check (bit B) (fun i => P (lo i) (sample (hi i)))) :
    Computes (bit B) (fun i => size (P i) (a i)) := by
  apply countLevelPC (T:=fun i => slice (P i) (a i)) _ u (fun _ _ ⟨r,e,_⟩ => ⟨r,e⟩)
  exact ((levelPC (u.ap ident.left) ident.right).both h).congr
    fun _ => (slice_iff (l _) _).symm

theorem weighted_union {P : N M → Real M → Prop}
    (l : ∀ i, Local n (P i))
    (h : Check (bit B) (fun i => P (lo i) (sample (hi i))))
    (price : ∀ i, stretch (size (P i) n) (plus k (S i)) ≤ pow n) (t : N M) :
    stretch (size (fun r => ∃ i, i < t ∧ P i r) n) k ≤ pow n := by
  let F := fun i => slice (P i) n
  have seq : SeqDef M F := by
    intro Γ A i j a b
    have u : D A (fun z => P (i z) (sample (j z))) :=
      (h.localPred (a.cp b)).congr fun _ => by rw [lo_cp,hi_cp]
    exact ((levelD (Num.const n) b).and u).congr fun _ => (slice_iff (l _) _).symm
  have sub (i w) (u : F i w) : Level n w := ⟨u.choose,u.choose_spec.1⟩
  have eq : slice (fun r => ∃ i, i < t ∧ P i r) n = Rows F t := by
    funext w
    apply propext
    exact ⟨fun ⟨r,e,i,a,b⟩ => ⟨i,a,r,e,b⟩,fun ⟨i,a,r,e,b⟩ => ⟨r,e,i,a,b⟩⟩
  unfold size
  rw [eq]
  exact geom_sum seq sub price t

def event (e : N M) (B : Real M) (q : N M) (z : Real M) :=
  writes e (join B z) (lo q) (lo (hi q)) (sample (hi q))

def cheap (e : N M) (B : Real M) (k q : N M) :=
  stretch (size (event e B q) (lo q)) k < pow (lo q)

def paid (e : N M) (B : Real M) (k q : N M) (z : Real M) :=
  cheap e B k q ∧ event e B q z

variable {e : N M} {X Y : N M → Real M}

theorem eventL (e : N M) (B : Real M) (q : N M) : Local (lo q) (event e B q) :=
  fun _ _ g u => writes.localize u (weave (same _ _) g)

theorem eventPC (e : N M) (p : Digits B X) (q : Computes (bit B) a) (s : Digits B Y) :
    Check (bit B) (fun i => event e (X i) (a i) (Y i)) :=
  writesPC e (p.weave s) q.left q.right.left (Digits.word q.right)

theorem eventR (e : N M) (B : Real M) (q : N M) : Region M (event e B q) :=
  checked_region (eventL _ _ _)
    (eventPC e (Digits.fixed (TLe.refl B)) (kon q) (Digits.word ident))

theorem eventCount (e : N M) (p : Digits B X) (q : Computes (bit B) a) :
    Computes (bit B) (fun i => size (event e (X i) (a i)) (lo (a i))) :=
  sizePC (P:=fun i => event e (X i) (a i)) q.left (fun _ => eventL _ _ _)
    (eventPC e (p.pre ident.left) (q.ap ident.left) (Digits.word ident.right))

theorem paidPC (e : N M) (p : Digits B X) (k : Computes (bit B) b)
    (q : Computes (bit B) a) (s : Digits B Y) :
    Check (bit B) (fun i => paid e (X i) (b i) (a i) (Y i)) :=
  (Check.lt (shiftPC (eventCount e p q) k) (shiftPC (kon 1) q.left)).both
    (eventPC e p q s)

theorem paidL (e : N M) (B : Real M) (k q : N M) : Local (lo q) (paid e B k q) :=
  fun _ _ g u => ⟨u.1,eventL _ _ _ _ _ g u.2⟩

theorem event_oracle (e : N M) (g : Agree B A (lo q)) :
    event e B q = event e A q := by
  funext z
  apply propext
  exact ⟨fun u => writes.localize u (weave g (same _ _)),
    fun u => writes.localize u (weave (flip g) (same _ _))⟩

theorem paid_change (p : paid e B k q r) (g : Agree B A (lo q)) (u : Agree r s (lo q)) :
    paid e A k q s := by
  apply paidL _ _ _ _ _ _ u
  unfold paid cheap
  rw [← event_oracle e g]
  exact p

theorem event_price (p : cheap e B k q) (h : lo q ≤ n) :
    stretch (size (event e B q) n) k ≤ pow n := by
  obtain ⟨d,rfl⟩ := apart h
  rw [size_scale (eventR _ _ _) (eventL _ _ _),stretch_swap]
  exact ll (stretch_mono d (show stretch (size (event e B q) (lo q)) k ≤ pow (lo q)
    from .inr p)) (.inl (stretch_assoc _ _ _).symm)

end LeastPredecessor.Internal
