import Target
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

private inductive BTree where
  | l (v : ℕ)
  | n (a b : BTree)

private def BTree.get : BTree → ℕ → ℕ
  | .l v, _ => v
  | .n a b, i => if i % 2 = 0 then a.get (i / 2) else b.get (i / 2)

private def cTree : BTree :=
  (.n (.n (.n (.n (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 0) (.l 0)) (.n (.l 1) (.l 4)))) (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 1) (.l 1)) (.n (.l 5) (.l 18))))) (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 1) (.l 1)) (.n (.l 5) (.l 18)))) (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 5) (.l 5)) (.n (.l 19) (.l 66)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 0) (.l 0)) (.n (.l 1) (.l 4)))) (.n (.n (.n (.l 1) (.l 0)) (.n (.l 5) (.l 5))) (.n (.n (.l 1) (.l 1)) (.n (.l 19) (.l 66))))) (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 5) (.l 5))) (.n (.n (.l 1) (.l 1)) (.n (.l 19) (.l 66)))) (.n (.n (.n (.l 5) (.l 0)) (.n (.l 19) (.l 19))) (.n (.n (.l 19) (.l 19)) (.n (.l 205) (.l 678))))))) (.n (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0))) (.n (.n (.l 0) (.l 0)) (.n (.l 0) (.l 0)))) (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 1) (.l 1)) (.n (.l 5) (.l 18))))) (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 1) (.l 1)) (.n (.l 5) (.l 18)))) (.n (.n (.n (.l 5) (.l 0)) (.n (.l 5) (.l 5))) (.n (.n (.l 19) (.l 19)) (.n (.l 71) (.l 246)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 1) (.l 1))) (.n (.n (.l 0) (.l 0)) (.n (.l 1) (.l 4)))) (.n (.n (.n (.l 4) (.l 0)) (.n (.l 18) (.l 18))) (.n (.n (.l 4) (.l 4)) (.n (.l 66) (.l 228))))) (.n (.n (.n (.n (.l 4) (.l 0)) (.n (.l 18) (.l 18))) (.n (.n (.l 4) (.l 4)) (.n (.l 66) (.l 228)))) (.n (.n (.n (.l 52) (.l 0)) (.n (.l 186) (.l 186))) (.n (.n (.l 176) (.l 176)) (.n (.l 1758) (.l 5784)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 4) (.l 4))) (.n (.n (.l 1) (.l 1)) (.n (.l 14) (.l 48)))) (.n (.n (.n (.l 4) (.l 0)) (.n (.l 14) (.l 14))) (.n (.n (.l 14) (.l 14)) (.n (.l 134) (.l 440))))) (.n (.n (.n (.n (.l 4) (.l 0)) (.n (.l 14) (.l 14))) (.n (.n (.l 14) (.l 14)) (.n (.l 134) (.l 440)))) (.n (.n (.n (.l 14) (.l 0)) (.n (.l 46) (.l 46))) (.n (.n (.l 134) (.l 134)) (.n (.l 1106) (.l 3560)))))) (.n (.n (.n (.n (.n (.l 0) (.l 0)) (.n (.l 4) (.l 4))) (.n (.n (.l 0) (.l 0)) (.n (.l 14) (.l 48)))) (.n (.n (.n (.l 4) (.l 0)) (.n (.l 52) (.l 52))) (.n (.n (.l 14) (.l 14)) (.n (.l 448) (.l 1448))))) (.n (.n (.n (.n (.l 4) (.l 0)) (.n (.l 52) (.l 52))) (.n (.n (.l 14) (.l 14)) (.n (.l 448) (.l 1448)))) (.n (.n (.n (.l 52) (.l 0)) (.n (.l 484) (.l 484))) (.n (.n (.l 448) (.l 448)) (.n (.l 9428) (.l 29704))))))) (.n (.n (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 4) (.l 4))) (.n (.n (.l 1) (.l 1)) (.n (.l 14) (.l 48)))) (.n (.n (.n (.l 14) (.l 0)) (.n (.l 48) (.l 48))) (.n (.n (.l 46) (.l 46)) (.n (.l 432) (.l 1416))))) (.n (.n (.n (.n (.l 14) (.l 0)) (.n (.l 48) (.l 48))) (.n (.n (.l 46) (.l 46)) (.n (.l 432) (.l 1416)))) (.n (.n (.n (.l 134) (.l 0)) (.n (.l 432) (.l 432))) (.n (.n (.l 1106) (.l 1106)) (.n (.l 8952) (.l 28752)))))) (.n (.n (.n (.n (.n (.l 1) (.l 0)) (.n (.l 18) (.l 18))) (.n (.n (.l 1) (.l 1)) (.n (.l 60) (.l 204)))) (.n (.n (.n (.l 48) (.l 0)) (.n (.l 478) (.l 478))) (.n (.n (.l 156) (.l 156)) (.n (.l 3874) (.l 12464))))) (.n (.n (.n (.n (.l 48) (.l 0)) (.n (.l 478) (.l 478))) (.n (.n (.l 156) (.l 156)) (.n (.l 3874) (.l 12464)))) (.n (.n (.n (.l 1134) (.l 0)) (.n (.l 9398) (.l 9398))) (.n (.n (.l 8826) (.l 8826)) (.n (.l 166942) (.l 524288)))))))))

private def pow2eTree : BTree :=
  (.n (.n (.n (.n (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 1) (.l 2))) (.n (.n (.l 1) (.l 2)) (.n (.l 2) (.l 8)))) (.n (.n (.n (.l 1) (.l 1)) (.n (.l 1) (.l 2))) (.n (.n (.l 2) (.l 4)) (.n (.l 4) (.l 16))))) (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 1) (.l 2))) (.n (.n (.l 2) (.l 4)) (.n (.l 4) (.l 16)))) (.n (.n (.n (.l 1) (.l 1)) (.n (.l 1) (.l 2))) (.n (.n (.l 4) (.l 8)) (.n (.l 8) (.l 32)))))) (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 2) (.l 4))) (.n (.n (.l 1) (.l 2)) (.n (.l 4) (.l 16)))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 4) (.l 8)) (.n (.l 16) (.l 64))))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 4) (.l 8)) (.n (.l 16) (.l 64)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 8) (.l 16))) (.n (.n (.l 16) (.l 32)) (.n (.l 64) (.l 256))))))) (.n (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 1) (.l 2))) (.n (.n (.l 1) (.l 2)) (.n (.l 2) (.l 8)))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 2) (.l 4))) (.n (.n (.l 4) (.l 8)) (.n (.l 8) (.l 32))))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 2) (.l 4))) (.n (.n (.l 4) (.l 8)) (.n (.l 8) (.l 32)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 4) (.l 8))) (.n (.n (.l 16) (.l 32)) (.n (.l 32) (.l 128)))))) (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 2) (.l 4)) (.n (.l 8) (.l 32)))) (.n (.n (.n (.l 8) (.l 8)) (.n (.l 16) (.l 32))) (.n (.n (.l 16) (.l 32)) (.n (.l 64) (.l 256))))) (.n (.n (.n (.n (.l 8) (.l 8)) (.n (.l 16) (.l 32))) (.n (.n (.l 16) (.l 32)) (.n (.l 64) (.l 256)))) (.n (.n (.n (.l 32) (.l 32)) (.n (.l 64) (.l 128))) (.n (.n (.l 128) (.l 256)) (.n (.l 512) (.l 2048)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 2) (.l 4))) (.n (.n (.l 2) (.l 4)) (.n (.l 8) (.l 32)))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 8) (.l 16)) (.n (.l 32) (.l 128))))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 8) (.l 16)) (.n (.l 32) (.l 128)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 8) (.l 16))) (.n (.n (.l 32) (.l 64)) (.n (.l 128) (.l 512)))))) (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 4) (.l 8))) (.n (.n (.l 2) (.l 4)) (.n (.l 16) (.l 64)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 16) (.l 32)) (.n (.l 128) (.l 512))))) (.n (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 16) (.l 32)) (.n (.l 128) (.l 512)))) (.n (.n (.n (.l 16) (.l 16)) (.n (.l 64) (.l 128))) (.n (.n (.l 128) (.l 256)) (.n (.l 1024) (.l 4096))))))) (.n (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 4) (.l 8)) (.n (.l 16) (.l 64)))) (.n (.n (.n (.l 8) (.l 8)) (.n (.l 16) (.l 32))) (.n (.n (.l 32) (.l 64)) (.n (.l 128) (.l 512))))) (.n (.n (.n (.n (.l 8) (.l 8)) (.n (.l 16) (.l 32))) (.n (.n (.l 32) (.l 64)) (.n (.l 128) (.l 512)))) (.n (.n (.n (.l 32) (.l 32)) (.n (.l 64) (.l 128))) (.n (.n (.l 256) (.l 512)) (.n (.l 1024) (.l 4096)))))) (.n (.n (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 8) (.l 16)) (.n (.l 64) (.l 256)))) (.n (.n (.n (.l 32) (.l 32)) (.n (.l 128) (.l 256))) (.n (.n (.l 128) (.l 256)) (.n (.l 1024) (.l 4096))))) (.n (.n (.n (.n (.l 32) (.l 32)) (.n (.l 128) (.l 256))) (.n (.n (.l 128) (.l 256)) (.n (.l 1024) (.l 4096)))) (.n (.n (.n (.l 256) (.l 256)) (.n (.l 1024) (.l 2048))) (.n (.n (.l 2048) (.l 4096)) (.n (.l 16384) (.l 65536))))))))) (.n (.n (.n (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 2) (.l 4))) (.n (.n (.l 1) (.l 2)) (.n (.l 4) (.l 16)))) (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 4) (.l 8)) (.n (.l 16) (.l 64))))) (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 4) (.l 8))) (.n (.n (.l 4) (.l 8)) (.n (.l 16) (.l 64)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 8) (.l 16))) (.n (.n (.l 16) (.l 32)) (.n (.l 64) (.l 256)))))) (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 4) (.l 8))) (.n (.n (.l 1) (.l 2)) (.n (.l 8) (.l 32)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 8) (.l 16)) (.n (.l 64) (.l 256))))) (.n (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 8) (.l 16)) (.n (.l 64) (.l 256)))) (.n (.n (.n (.l 16) (.l 16)) (.n (.l 64) (.l 128))) (.n (.n (.l 64) (.l 128)) (.n (.l 512) (.l 2048))))))) (.n (.n (.n (.n (.n (.n (.l 1) (.l 1)) (.n (.l 2) (.l 4))) (.n (.n (.l 1) (.l 2)) (.n (.l 4) (.l 16)))) (.n (.n (.n (.l 4) (.l 4)) (.n (.l 8) (.l 16))) (.n (.n (.l 8) (.l 16)) (.n (.l 32) (.l 128))))) (.n (.n (.n (.n (.l 4) (.l 4)) (.n (.l 8) (.l 16))) (.n (.n (.l 8) (.l 16)) (.n (.l 32) (.l 128)))) (.n (.n (.n (.l 16) (.l 16)) (.n (.l 32) (.l 64))) (.n (.n (.l 64) (.l 128)) (.n (.l 256) (.l 1024)))))) (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 8) (.l 16))) (.n (.n (.l 2) (.l 4)) (.n (.l 16) (.l 64)))) (.n (.n (.n (.l 16) (.l 16)) (.n (.l 64) (.l 128))) (.n (.n (.l 32) (.l 64)) (.n (.l 256) (.l 1024))))) (.n (.n (.n (.n (.l 16) (.l 16)) (.n (.l 64) (.l 128))) (.n (.n (.l 32) (.l 64)) (.n (.l 256) (.l 1024)))) (.n (.n (.n (.l 128) (.l 128)) (.n (.l 512) (.l 1024))) (.n (.n (.l 512) (.l 1024)) (.n (.l 4096) (.l 16384)))))))) (.n (.n (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 8) (.l 16))) (.n (.n (.l 4) (.l 8)) (.n (.l 32) (.l 128)))) (.n (.n (.n (.l 8) (.l 8)) (.n (.l 32) (.l 64))) (.n (.n (.l 32) (.l 64)) (.n (.l 256) (.l 1024))))) (.n (.n (.n (.n (.l 8) (.l 8)) (.n (.l 32) (.l 64))) (.n (.n (.l 32) (.l 64)) (.n (.l 256) (.l 1024)))) (.n (.n (.n (.l 32) (.l 32)) (.n (.l 128) (.l 256))) (.n (.n (.l 256) (.l 512)) (.n (.l 2048) (.l 8192)))))) (.n (.n (.n (.n (.n (.l 2) (.l 2)) (.n (.l 16) (.l 32))) (.n (.n (.l 4) (.l 8)) (.n (.l 64) (.l 256)))) (.n (.n (.n (.l 16) (.l 16)) (.n (.l 128) (.l 256))) (.n (.n (.l 64) (.l 128)) (.n (.l 1024) (.l 4096))))) (.n (.n (.n (.n (.l 16) (.l 16)) (.n (.l 128) (.l 256))) (.n (.n (.l 64) (.l 128)) (.n (.l 1024) (.l 4096)))) (.n (.n (.n (.l 128) (.l 128)) (.n (.l 1024) (.l 2048))) (.n (.n (.l 1024) (.l 2048)) (.n (.l 16384) (.l 65536))))))) (.n (.n (.n (.n (.n (.n (.l 4) (.l 4)) (.n (.l 16) (.l 32))) (.n (.n (.l 8) (.l 16)) (.n (.l 64) (.l 256)))) (.n (.n (.n (.l 32) (.l 32)) (.n (.l 128) (.l 256))) (.n (.n (.l 128) (.l 256)) (.n (.l 1024) (.l 4096))))) (.n (.n (.n (.n (.l 32) (.l 32)) (.n (.l 128) (.l 256))) (.n (.n (.l 128) (.l 256)) (.n (.l 1024) (.l 4096)))) (.n (.n (.n (.l 256) (.l 256)) (.n (.l 1024) (.l 2048))) (.n (.n (.l 2048) (.l 4096)) (.n (.l 16384) (.l 65536)))))) (.n (.n (.n (.n (.n (.l 8) (.l 8)) (.n (.l 64) (.l 128))) (.n (.n (.l 16) (.l 32)) (.n (.l 256) (.l 1024)))) (.n (.n (.n (.l 128) (.l 128)) (.n (.l 1024) (.l 2048))) (.n (.n (.l 512) (.l 1024)) (.n (.l 8192) (.l 32768))))) (.n (.n (.n (.n (.l 128) (.l 128)) (.n (.l 1024) (.l 2048))) (.n (.n (.l 512) (.l 1024)) (.n (.l 8192) (.l 32768)))) (.n (.n (.n (.l 2048) (.l 2048)) (.n (.l 16384) (.l 32768))) (.n (.n (.l 16384) (.l 32768)) (.n (.l 262144) (.l 1048576))))))))))

private def eMask (mask : ℕ) : ℕ :=
  (weissEdges.filter fun p => Nat.testBit mask p.1.val && Nat.testBit mask p.2.val).length

private def submaskSum : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, t, comp => cTree.get t * pow2eTree.get (comp * 2)
  | k + 1, m, t, comp =>
    if Nat.testBit m k then
      submaskSum k m (t + 2 ^ k) comp + submaskSum k m t (comp + 2 ^ k)
    else
      submaskSum k m t comp

private theorem pow2eTree_eq_aux :
    ∀ a : Fin 16, ∀ b : Fin 32,
      pow2eTree.get (a.val * 32 + b.val) = 2 ^ eMask (a.val * 32 + b.val) := by
  decide

private theorem pow2eTree_eq (m : ℕ) (hm : m < 512) :
    pow2eTree.get m = 2 ^ eMask m := by
  have h := pow2eTree_eq_aux ⟨m / 32, by omega⟩ ⟨m % 32, by omega⟩
  have heq : m / 32 * 32 + m % 32 = m := by omega
  simpa [heq] using h

private theorem dp_chunk (k : ℕ) (hk : k < 8) :
    (∀ b : Fin 32, submaskSum 8 (k * 32 + b.val) 0 0 = pow2eTree.get ((k * 32 + b.val) * 2 + 1)) := by
  match k, hk with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide
  | 4, _ => decide
  | 5, _ => decide
  | 6, _ => decide
  | 7, _ => decide

private theorem dp_table_ok (m : ℕ) (hm : m < 256) :
    submaskSum 8 m 0 0 = pow2eTree.get (m * 2 + 1) := by
  have h := dp_chunk (m / 32) (by omega) ⟨m % 32, by omega⟩
  have heq : m / 32 * 32 + m % 32 = m := by omega
  simpa [heq] using h

private theorem cTree_top : cTree.get 255 = 2 ^ 19 := by
  decide

private theorem pow2eTree_zero : pow2eTree.get 0 = 1 := by
  decide

private def weissEdgeList : List (Sym2 (Fin 9)) :=
  weissEdges.map fun p => s(p.1, p.2)

private def weissEdgeFinset : Finset (Sym2 (Fin 9)) :=
  weissEdgeList.toFinset

private theorem weissEdgeList_nodup : weissEdgeList.Nodup := by
  decide

private theorem weissEdgeFinset_card : weissEdgeFinset.card = 20 := by
  decide

private theorem weissEdgeFinset_not_diag : ∀ e ∈ weissEdgeFinset, ¬ e.IsDiag := by
  decide

private theorem weissExample_adj_iff (u v : Fin 9) :
    weissExample.Adj u v ↔ s(u, v) ∈ weissEdgeFinset := by
  have h : ∀ a b : Fin 9, (a ≠ b ∧ ((a, b) ∈ weissEdges ∨ (b, a) ∈ weissEdges)) ↔
      s(a, b) ∈ weissEdgeFinset := by decide
  simpa [weissExample, SimpleGraph.fromRel_adj] using h u v

private def graphOf (F : Finset (Sym2 (Fin 9))) : SimpleGraph (Fin 9) :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 (Fin 9)))

private theorem graphOf_adj_iff {F : Finset (Sym2 (Fin 9))} (hF : F ⊆ weissEdgeFinset)
    (u v : Fin 9) : (graphOf F).Adj u v ↔ s(u, v) ∈ F := by
  simp only [graphOf, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    have hnd := weissEdgeFinset_not_diag s(u, v) (hF h)
    exact Sym2.mk_isDiag_iff.not.mp hnd

private theorem graphOf_le {F : Finset (Sym2 (Fin 9))} (hF : F ⊆ weissEdgeFinset) :
    graphOf F ≤ weissExample := by
  intro u v huv
  rw [weissExample_adj_iff]
  exact hF ((graphOf_adj_iff hF u v).mp huv)

private theorem graphOf_injOn :
    Set.InjOn graphOf (weissEdgeFinset.powerset : Set (Finset (Sym2 (Fin 9)))) := by
  intro F₁ hF₁ F₂ hF₂ hEq
  rw [Finset.mem_coe, Finset.mem_powerset] at hF₁ hF₂
  ext e
  refine Sym2.inductionOn e fun u v => ?_
  rw [← graphOf_adj_iff hF₁, ← graphOf_adj_iff hF₂, hEq]

private theorem graphOf_surj {H : SimpleGraph (Fin 9)} (hH : H ≤ weissExample) :
    ∃ F ∈ weissEdgeFinset.powerset, graphOf F = H := by
  classical
  refine ⟨weissEdgeFinset.filter (fun e => e ∈ H.edgeSet), ?_, ?_⟩
  · rw [Finset.mem_powerset]
    exact Finset.filter_subset _ _
  · ext u v
    have hsub : weissEdgeFinset.filter (fun e => e ∈ H.edgeSet) ⊆ weissEdgeFinset :=
      Finset.filter_subset _ _
    rw [graphOf_adj_iff hsub, Finset.mem_filter, SimpleGraph.mem_edgeSet]
    exact ⟨fun h => h.2, fun h => ⟨(weissExample_adj_iff u v).mp (hH h), h⟩⟩

private theorem weissSpanning_ncard : (weissSpanning weissExample).ncard = 2 ^ 20 := by
  classical
  have himg : weissSpanning weissExample =
      ↑(weissEdgeFinset.powerset.image graphOf) := by
    rw [Finset.coe_image]
    ext H
    simp only [weissSpanning, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hH
      exact graphOf_surj hH
    · rintro ⟨F, hF, rfl⟩
      exact graphOf_le (Finset.mem_powerset.mp hF)
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn graphOf_injOn,
    Finset.card_powerset, weissEdgeFinset_card]

private def edgesIn (S : Finset (Fin 9)) : Finset (Sym2 (Fin 9)) :=
  weissEdgeFinset.filter fun e => ∀ v ∈ e, v ∈ S

private theorem edgesIn_subset (S : Finset (Fin 9)) : edgesIn S ⊆ weissEdgeFinset :=
  Finset.filter_subset _ _

private theorem mem_edgesIn_iff {S : Finset (Fin 9)} {u v : Fin 9} :
    s(u, v) ∈ edgesIn S ↔ s(u, v) ∈ weissEdgeFinset ∧ u ∈ S ∧ v ∈ S := by
  simp only [edgesIn, Finset.mem_filter, Sym2.mem_iff]
  constructor
  · rintro ⟨he, hS⟩
    exact ⟨he, hS u (Or.inl rfl), hS v (Or.inr rfl)⟩
  · rintro ⟨he, hu, hv⟩
    refine ⟨he, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> assumption

private def bitSet (mask : ℕ) : Finset (Fin 9) :=
  Finset.univ.filter fun v : Fin 9 => Nat.testBit mask v.val

private theorem mem_bitSet (mask : ℕ) (v : Fin 9) :
    v ∈ bitSet mask ↔ Nat.testBit mask v.val = true := by
  simp [bitSet]

private theorem edgesIn_bitSet_card (mask : ℕ) : (edgesIn (bitSet mask)).card = eMask mask := by
  have h1 : edgesIn (bitSet mask) =
      (weissEdgeList.filter fun e => decide (∀ v ∈ e, v ∈ bitSet mask)).toFinset := by
    ext e
    simp [edgesIn, weissEdgeFinset, weissEdgeList]
  rw [h1, List.toFinset_card_of_nodup (weissEdgeList_nodup.filter _)]
  unfold weissEdgeList eMask
  rw [List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro p _
  dsimp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_iff, Bool.and_eq_true, mem_bitSet, Sym2.mem_iff]
  constructor
  · intro h
    exact ⟨h p.1 (Or.inl rfl), h p.2 (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ v (rfl | rfl) <;> assumption

private noncomputable def connOn (S : Finset (Fin 9)) : Finset (Finset (Sym2 (Fin 9))) := by
  classical
  exact (edgesIn S).powerset.filter fun F => ∀ u ∈ S, ∀ v ∈ S, (graphOf F).Reachable u v

private theorem connOn_univ_ncard :
    (weissConnectedSpanning weissExample).ncard = (connOn Finset.univ).card := by
  classical
  have hinj : Set.InjOn graphOf (connOn Finset.univ : Set (Finset (Sym2 (Fin 9)))) := by
    refine graphOf_injOn.mono ?_
    intro F hF
    simp only [connOn, Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hF ⊢
    exact hF.1.trans (edgesIn_subset _)
  have himg : weissConnectedSpanning weissExample =
      ↑((connOn Finset.univ).image graphOf) := by
    rw [Finset.coe_image]
    ext H
    simp only [weissConnectedSpanning, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨hH, hconn⟩
      rcases graphOf_surj hH with ⟨F, hF, rfl⟩
      refine ⟨F, ?_, rfl⟩
      simp only [connOn, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, fun u _ v _ => hconn u v⟩
      intro e he
      rw [edgesIn, Finset.mem_filter]
      exact ⟨Finset.mem_powerset.mp hF he, fun _ _ => Finset.mem_univ _⟩
    · rintro ⟨F, hF, rfl⟩
      simp only [connOn, Finset.mem_filter, Finset.mem_powerset] at hF
      refine ⟨graphOf_le (hF.1.trans (edgesIn_subset _)),
        ⟨fun u v => hF.2 u (Finset.mem_univ _) v (Finset.mem_univ _)⟩⟩
  rw [himg, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]

private theorem walk_in_sub {S T : Finset (Fin 9)} {F : Finset (Sym2 (Fin 9))}
    (hFS : F ⊆ edgesIn S)
    (hT : ∀ v, v ∈ T ↔ v ∈ S ∧ (graphOf F).Reachable 0 v)
    {u v : Fin 9} (hu : u ∈ T) (p : (graphOf F).Walk u v) :
    (graphOf (F ∩ edgesIn T)).Reachable u v := by
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c hab p ih =>
    have hFsub : F ⊆ weissEdgeFinset := hFS.trans (edgesIn_subset S)
    have hFTsub : F ∩ edgesIn T ⊆ weissEdgeFinset := Finset.inter_subset_left.trans hFsub
    have habF : s(a, b) ∈ F := (graphOf_adj_iff hFsub a b).mp hab
    have habS : s(a, b) ∈ edgesIn S := hFS habF
    have hmemS := mem_edgesIn_iff.mp habS
    have ha0 : (graphOf F).Reachable 0 a := ((hT a).mp hu).2
    have hb0 : (graphOf F).Reachable 0 b := ha0.trans (SimpleGraph.Adj.reachable hab)
    have hbT : b ∈ T := (hT b).mpr ⟨hmemS.2.2, hb0⟩
    have habFT : s(a, b) ∈ F ∩ edgesIn T :=
      Finset.mem_inter.mpr ⟨habF, mem_edgesIn_iff.mpr ⟨hmemS.1, hu, hbT⟩⟩
    have hab' : (graphOf (F ∩ edgesIn T)).Adj a b :=
      (graphOf_adj_iff hFTsub a b).mpr habFT
    exact hab'.reachable.trans (ih hbT)

private theorem walk_stays_in_T {S T : Finset (Fin 9)} {F₁ F₂ : Finset (Sym2 (Fin 9))}
    (hF₁ : F₁ ⊆ edgesIn T) (hF₂ : F₂ ⊆ edgesIn (S \ T))
    {u v : Fin 9} (hu : u ∈ T) (p : (graphOf (F₁ ∪ F₂)).Walk u v) : v ∈ T := by
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    have hFsub : F₁ ∪ F₂ ⊆ weissEdgeFinset :=
      Finset.union_subset (hF₁.trans (edgesIn_subset _)) (hF₂.trans (edgesIn_subset _))
    have habU : s(a, b) ∈ F₁ ∪ F₂ := (graphOf_adj_iff hFsub a b).mp hab
    have hbT : b ∈ T := by
      rcases Finset.mem_union.mp habU with h1 | h2
      · exact (mem_edgesIn_iff.mp (hF₁ h1)).2.2
      · exfalso
        exact (Finset.mem_sdiff.mp (mem_edgesIn_iff.mp (hF₂ h2)).2.1).2 hu
    exact ih hbT

private theorem component_partition_identity (S : Finset (Fin 9)) (h0 : (0 : Fin 9) ∈ S) :
    ∑ T ∈ S.powerset.filter (fun T => (0 : Fin 9) ∈ T),
      (connOn T).card * 2 ^ (edgesIn (S \ T)).card = 2 ^ (edgesIn S).card := by
  classical
  let subs := S.powerset.filter (fun T => (0 : Fin 9) ∈ T)
  let pairSet : Finset (Σ T : Finset (Fin 9), Finset (Sym2 (Fin 9)) × Finset (Sym2 (Fin 9))) :=
    subs.sigma fun T => connOn T ×ˢ (edgesIn (S \ T)).powerset
  have hcard_pair : pairSet.card =
      ∑ T ∈ subs, (connOn T).card * 2 ^ (edgesIn (S \ T)).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.card_product, Finset.card_powerset]
  rw [← hcard_pair, ← Finset.card_powerset]
  refine Finset.card_bij (fun x _ => x.2.1 ∪ x.2.2) ?_ ?_ ?_
  · intro x hx
    simp only [pairSet, Finset.mem_sigma, Finset.mem_product, connOn, Finset.mem_filter,
      Finset.mem_powerset, subs] at hx ⊢
    refine Finset.union_subset ?_ ?_
    · intro e he
      have h1 := hx.2.1.1 he
      simp only [edgesIn, Finset.mem_filter] at h1 ⊢
      exact ⟨h1.1, fun v hv => hx.1.1 (h1.2 v hv)⟩
    · intro e he
      have h2 := hx.2.2 he
      simp only [edgesIn, Finset.mem_filter] at h2 ⊢
      exact ⟨h2.1, fun v hv => (Finset.mem_sdiff.mp (h2.2 v hv)).1⟩
  · intro x hx y hy hEq
    simp only [pairSet, Finset.mem_sigma, Finset.mem_product, connOn, Finset.mem_filter,
      Finset.mem_powerset, subs] at hx hy
    have hcomp : ∀ (z : Σ T : Finset (Fin 9), Finset (Sym2 (Fin 9)) × Finset (Sym2 (Fin 9))),
        z.1 ⊆ S → (0 : Fin 9) ∈ z.1 → z.2.1 ⊆ edgesIn z.1 →
        (∀ u ∈ z.1, ∀ v ∈ z.1, (graphOf z.2.1).Reachable u v) →
        z.2.2 ⊆ edgesIn (S \ z.1) →
        ∀ v, v ∈ z.1 ↔ (graphOf (z.2.1 ∪ z.2.2)).Reachable 0 v := by
      intro z _ hz0 hz1 hzc hz2 v
      constructor
      · intro hv
        have hr : (graphOf z.2.1).Reachable 0 v := hzc 0 hz0 v hv
        refine hr.mono ?_
        intro a b hab
        have hz1sub := hz1.trans (edgesIn_subset _)
        have hUsub := Finset.union_subset hz1sub (hz2.trans (edgesIn_subset _))
        rw [graphOf_adj_iff hUsub]
        exact Finset.mem_union_left _ ((graphOf_adj_iff hz1sub a b).mp hab)
      · rintro ⟨p⟩
        exact walk_stays_in_T hz1 hz2 hz0 p
    have hT : x.1 = y.1 := by
      ext v
      rw [hcomp x hx.1.1 hx.1.2 hx.2.1.1 hx.2.1.2 hx.2.2,
          hcomp y hy.1.1 hy.1.2 hy.2.1.1 hy.2.1.2 hy.2.2, hEq]
    have hdisj : ∀ T (F₁ F₂ : Finset (Sym2 (Fin 9))),
        F₁ ⊆ edgesIn T → F₂ ⊆ edgesIn (S \ T) →
        (F₁ ∪ F₂) ∩ edgesIn T = F₁ ∧ (F₁ ∪ F₂) ∩ edgesIn (S \ T) = F₂ := by
      intro T F₁ F₂ h1 h2
      constructor
      · ext e
        refine Sym2.inductionOn e fun u v => ?_
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h12 | h22, hT⟩
          · exact h12
          · exfalso
            exact (Finset.mem_sdiff.mp (mem_edgesIn_iff.mp (h2 h22)).2.1).2 (mem_edgesIn_iff.mp hT).2.1
        · intro h
          exact ⟨Or.inl h, h1 h⟩
      · ext e
        refine Sym2.inductionOn e fun u v => ?_
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨h12 | h22, hST⟩
          · exfalso
            exact (Finset.mem_sdiff.mp (mem_edgesIn_iff.mp hST).2.1).2 (mem_edgesIn_iff.mp (h1 h12)).2.1
          · exact h22
        · intro h
          exact ⟨Or.inr h, h2 h⟩
    cases x with | mk Tx Fx =>
    cases y with | mk Ty Fy =>
    dsimp only at hT hEq hx hy
    subst hT
    have hxD := hdisj Tx Fx.1 Fx.2 hx.2.1.1 hx.2.2
    have hyD := hdisj Tx Fy.1 Fy.2 hy.2.1.1 hy.2.2
    have hF1 : Fx.1 = Fy.1 := by rw [← hxD.1, hEq, hyD.1]
    have hF2 : Fx.2 = Fy.2 := by rw [← hxD.2, hEq, hyD.2]
    cases Fx; cases Fy; dsimp only at hF1 hF2; subst hF1; subst hF2; rfl
  · intro F hF
    rw [Finset.mem_powerset] at hF
    let T := S.filter fun v => (graphOf F).Reachable 0 v
    have hTsub : T ⊆ S := Finset.filter_subset _ _
    have h0T : (0 : Fin 9) ∈ T := Finset.mem_filter.mpr ⟨h0, SimpleGraph.Reachable.refl 0⟩
    have hTiff : ∀ v, v ∈ T ↔ v ∈ S ∧ (graphOf F).Reachable 0 v := fun v => Finset.mem_filter
    refine ⟨⟨T, (F ∩ edgesIn T, F ∩ edgesIn (S \ T))⟩, ?_, ?_⟩
    · simp only [pairSet, Finset.mem_sigma, Finset.mem_product, connOn, Finset.mem_filter,
        Finset.mem_powerset, subs]
      refine ⟨⟨hTsub, h0T⟩, ⟨Finset.inter_subset_right, ?_⟩, Finset.inter_subset_right⟩
      intro u hu v hv
      have hu0 : (graphOf (F ∩ edgesIn T)).Reachable 0 u := by
        rcases ((hTiff u).mp hu).2 with ⟨p⟩
        exact walk_in_sub hF hTiff h0T p
      have hv0 : (graphOf (F ∩ edgesIn T)).Reachable 0 v := by
        rcases ((hTiff v).mp hv).2 with ⟨p⟩
        exact walk_in_sub hF hTiff h0T p
      exact hu0.symm.trans hv0
    · ext e
      refine Sym2.inductionOn e fun u v => ?_
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro he
        have heS := mem_edgesIn_iff.mp (hF he)
        have hadj : (graphOf F).Adj u v := (graphOf_adj_iff (hF.trans (edgesIn_subset _)) u v).mpr he
        by_cases hu : (graphOf F).Reachable 0 u
        · left
          refine ⟨he, mem_edgesIn_iff.mpr ⟨heS.1, (hTiff u).mpr ⟨heS.2.1, hu⟩,
            (hTiff v).mpr ⟨heS.2.2, hu.trans hadj.reachable⟩⟩⟩
        · right
          have hv : ¬ (graphOf F).Reachable 0 v := fun hv => hu (hv.trans hadj.symm.reachable)
          refine ⟨he, mem_edgesIn_iff.mpr ⟨heS.1,
            Finset.mem_sdiff.mpr ⟨heS.2.1, fun h => hu ((hTiff u).mp h).2⟩,
            Finset.mem_sdiff.mpr ⟨heS.2.2, fun h => hv ((hTiff v).mp h).2⟩⟩⟩

private theorem testBit_add_two_pow {a k : ℕ} (ha : a < 2 ^ k) (j : ℕ) :
    Nat.testBit (a + 2 ^ k) j = if j = k then true else Nat.testBit a j := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hjk : j = k
  · subst hjk
    rw [Nat.add_div_right _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha]
    simp
  · by_cases hlt : j < k
    · have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      have hd : (a + 2 ^ k) / 2 ^ j = a / 2 ^ j + 2 ^ (k - j) := by
        rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j)]
      have heven : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
      rcases heven with ⟨q, hq⟩
      simp only [hjk, ↓reduceIte, hd, hq]
      rw [Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod]
      simp
    · have hlt2 : a + 2 ^ k < 2 ^ j := by
        have hle : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at hle
        omega
      simp only [hjk, ↓reduceIte, Nat.div_eq_of_lt hlt2, Nat.div_eq_of_lt (by omega : a < 2 ^ j)]

private def submaskPairs : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => [(0, 0)]
  | k + 1, m =>
    if Nat.testBit m k then
      (submaskPairs k m).map (fun p => (p.1 + 2 ^ k, p.2)) ++
      (submaskPairs k m).map (fun p => (p.1, p.2 + 2 ^ k))
    else
      submaskPairs k m

private theorem submaskSum_eq_list_sum (k m t comp : ℕ) :
    submaskSum k m t comp =
      ((submaskPairs k m).map fun p => cTree.get (t + p.1) * pow2eTree.get ((comp + p.2) * 2)).sum := by
  induction k generalizing t comp with
  | zero => simp [submaskSum, submaskPairs]
  | succ k ih =>
    simp only [submaskSum, submaskPairs]
    split_ifs with h
    · rw [List.map_append, List.sum_append, List.map_map, List.map_map, ih, ih]
      congr 1
      · congr 1; ext p; simp [Nat.add_comm, Nat.add_left_comm]
      · congr 1; ext p; simp [Nat.add_comm, Nat.add_left_comm]
    · exact ih t comp

private theorem submaskPairs_spec (k m : ℕ) :
    ∀ p ∈ submaskPairs k m,
      p.1 < 2 ^ k ∧ p.2 < 2 ^ k ∧
      (∀ j, j < k →
        (Nat.testBit p.1 j = true → Nat.testBit m j = true) ∧
        (Nat.testBit p.2 j = true ↔ Nat.testBit m j = true ∧ Nat.testBit p.1 j = false)) := by
  induction k with
  | zero =>
    intro p hp
    simp only [submaskPairs, List.mem_singleton] at hp
    subst hp
    exact ⟨by decide, by decide, fun j hj => by omega⟩
  | succ k ih =>
    intro p hp
    simp only [submaskPairs] at hp
    split_ifs at hp with hm
    · rw [List.mem_append, List.mem_map, List.mem_map] at hp
      rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rcases ih q hq with ⟨hq1, hq2, hqb⟩
        refine ⟨by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
        rw [testBit_add_two_pow hq1 j]
        by_cases hjk : j = k
        · subst hjk
          simp [hm, Nat.testBit_lt_two_pow hq2]
        · have hj' : j < k := by omega
          simpa [hjk] using hqb j hj'
      · rcases ih q hq with ⟨hq1, hq2, hqb⟩
        refine ⟨by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
        rw [testBit_add_two_pow hq2 j]
        by_cases hjk : j = k
        · subst hjk
          simp [hm, Nat.testBit_lt_two_pow hq1]
        · have hj' : j < k := by omega
          simpa [hjk] using hqb j hj'
    · rcases ih p hp with ⟨hp1, hp2, hpb⟩
      refine ⟨by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ]; omega, fun j hj => ?_⟩
      by_cases hjk : j = k
      · subst hjk
        simp [hm, Nat.testBit_lt_two_pow hp1, Nat.testBit_lt_two_pow hp2]
      · exact hpb j (by omega)

private theorem submaskPairs_nodup_fst (k m : ℕ) : ((submaskPairs k m).map Prod.fst).Nodup := by
  induction k with
  | zero => simp [submaskPairs]
  | succ k ih =>
    simp only [submaskPairs]
    split_ifs with hm
    · rw [List.map_append, List.map_map, List.map_map, List.nodup_append]
      refine ⟨?_, ih, ?_⟩
      · have heq : (Prod.fst ∘ fun p : ℕ × ℕ => (p.1 + 2 ^ k, p.2)) = (· + 2 ^ k) ∘ Prod.fst := rfl
        rw [heq, ← List.map_map]
        exact ih.map (fun a b h => by omega)
      · intro a ha b hb hab
        rw [List.mem_map] at ha hb
        rcases ha with ⟨p, hp, rfl⟩
        rcases hb with ⟨q, hq, rfl⟩
        have hp1 := (submaskPairs_spec k m p hp).1
        have hq1 := (submaskPairs_spec k m q hq).1
        dsimp at hab
        omega
    · exact ih

private theorem lt_two_pow_of_testBit_false {s k : ℕ} (hs : s < 2 ^ (k + 1))
    (hsk : Nat.testBit s k = false) : s < 2 ^ k := by
  have hdiv : s / 2 ^ k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)]
    simpa [Nat.pow_succ, Nat.mul_comm] using hs
  have hmod : (s / 2 ^ k) % 2 = 0 := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, bne_eq_false_iff_eq] at hsk
    rw [Nat.and_comm, Nat.and_one_is_mod] at hsk
    exact hsk
  have hq0 : s / 2 ^ k = 0 := by
    generalize s / 2 ^ k = q at hdiv hmod ⊢
    omega
  exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos k)).mp hq0

private theorem submaskPairs_complete (k m s : ℕ) (hs : s < 2 ^ k)
    (hsub : ∀ j, j < k → Nat.testBit s j = true → Nat.testBit m j = true) :
    ∃ d, (s, d) ∈ submaskPairs k m := by
  induction k generalizing s with
  | zero =>
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨0, by simp [submaskPairs]⟩
  | succ k ih =>
    simp only [submaskPairs]
    split_ifs with hm
    · by_cases hsk : Nat.testBit s k = true
      · have hge : 2 ^ k ≤ s := by
          by_contra hlt
          have hlt' : s < 2 ^ k := by omega
          rw [Nat.testBit_lt_two_pow hlt'] at hsk
          exact Bool.false_ne_true hsk
        have hs' : s - 2 ^ k < 2 ^ k := by rw [Nat.pow_succ] at hs; omega
        have hsub' : ∀ j, j < k → Nat.testBit (s - 2 ^ k) j = true → Nat.testBit m j = true := by
          intro j hj hbj
          apply hsub j (by omega)
          have hadd : (s - 2 ^ k) + 2 ^ k = s := Nat.sub_add_cancel hge
          rw [← hadd, testBit_add_two_pow hs' j]
          have hjk : j ≠ k := by omega
          simp [hjk, hbj]
        rcases ih (s - 2 ^ k) hs' hsub' with ⟨d, hd⟩
        refine ⟨d, List.mem_append_left _ (List.mem_map.mpr ⟨(s - 2 ^ k, d), hd, ?_⟩)⟩
        exact Prod.ext (Nat.sub_add_cancel hge) rfl
      · have hskf : Nat.testBit s k = false := Bool.eq_false_iff.mpr hsk
        have hs' : s < 2 ^ k := lt_two_pow_of_testBit_false hs hskf
        rcases ih s hs' (fun j hj => hsub j (by omega)) with ⟨d, hd⟩
        exact ⟨d + 2 ^ k, List.mem_append_right _ (List.mem_map.mpr ⟨(s, d), hd, rfl⟩)⟩
    · have hskf : Nat.testBit s k = false := by
        cases h : Nat.testBit s k with
        | false => rfl
        | true => exfalso; exact hm (hsub k (Nat.lt_succ_self k) h)
      have hs' : s < 2 ^ k := lt_two_pow_of_testBit_false hs hskf
      exact ih s hs' (fun j hj => hsub j (by omega))

private theorem testBit_two_mul_add_one (a i : ℕ) :
    Nat.testBit (a * 2 + 1) i = if i = 0 then true else Nat.testBit a (i - 1) := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.testBit_succ]
    congr 1
    omega

private theorem testBit_two_mul (a i : ℕ) :
    Nat.testBit (a * 2) i = if i = 0 then false else Nat.testBit a (i - 1) := by
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ j =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Nat.testBit_succ]
    congr 1
    omega

private theorem lt_two_pow_of_lt_256 {a j : ℕ} (ha : a < 256) (hj : ¬ j < 8) : a < 2 ^ j := by
  have h1 : 2 ^ 8 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (2 ^ 8 : ℕ) = 256 := by decide
  omega

private theorem bitSet_inj_256 {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (h : bitSet (a * 2 + 1) = bitSet (b * 2 + 1)) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · have hmem : (⟨j + 1, by omega⟩ : Fin 9) ∈ bitSet (a * 2 + 1) ↔
        (⟨j + 1, by omega⟩ : Fin 9) ∈ bitSet (b * 2 + 1) := by rw [h]
    simp only [mem_bitSet, testBit_two_mul_add_one] at hmem
    simpa using hmem
  · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 ha hj),
        Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 hb hj)]

private theorem le_of_testBit_imp {a b k : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : ∀ j, j < k → Nat.testBit a j = true → Nat.testBit b j = true) : a ≤ b := by
  induction k generalizing a b with
  | zero => omega
  | succ k ih =>
    have ha' : a / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [Nat.pow_succ] using ha
    have hb' : b / 2 < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [Nat.pow_succ] using hb
    have hdiv : a / 2 ≤ b / 2 := ih ha' hb' (fun j hj hbj => by
      have := h (j + 1) (by omega)
      simp only [Nat.testBit_succ] at this
      exact this hbj)
    have hmod : a % 2 ≤ b % 2 := by
      by_cases ha0 : a % 2 = 0
      · omega
      · have h1 : Nat.testBit a 0 = true := by simp [Nat.testBit_zero]; omega
        have h2 : Nat.testBit b 0 = true := h 0 (Nat.zero_lt_succ k) h1
        simp only [Nat.testBit_zero, decide_eq_true_eq] at h2
        omega
    omega

private theorem connOn_bitSet_eq (m : ℕ) (hm : m < 256) :
    (connOn (bitSet (m * 2 + 1))).card = cTree.get m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have h0 : (0 : Fin 9) ∈ bitSet (m * 2 + 1) := by
      simp [mem_bitSet, testBit_two_mul_add_one]
    have hident := component_partition_identity (bitSet (m * 2 + 1)) h0
    have hdp := dp_table_ok m hm
    rw [submaskSum_eq_list_sum] at hdp
    have hpow : pow2eTree.get (m * 2 + 1) = 2 ^ (edgesIn (bitSet (m * 2 + 1))).card := by
      rw [edgesIn_bitSet_card, pow2eTree_eq (m * 2 + 1) (by omega)]
    rw [hpow] at hdp
    have hnodup_p : (submaskPairs 8 m).Nodup :=
      List.Nodup.of_map Prod.fst (submaskPairs_nodup_fst 8 m)
    have hsum_eq :
        ∑ T ∈ (bitSet (m * 2 + 1)).powerset.filter (fun T => (0 : Fin 9) ∈ T),
          (connOn T).card * 2 ^ (edgesIn (bitSet (m * 2 + 1) \ T)).card =
        ((submaskPairs 8 m).map fun p =>
          (connOn (bitSet (p.1 * 2 + 1))).card * pow2eTree.get (p.2 * 2)).sum := by
      rw [← List.sum_toFinset _ hnodup_p]
      symm
      refine Finset.sum_nbij (fun p => bitSet (p.1 * 2 + 1)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [List.mem_toFinset] at hp
        rcases submaskPairs_spec 8 m p hp with ⟨hp1, _, hpb⟩
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, by simp [mem_bitSet, testBit_two_mul_add_one]⟩
        intro v hv
        rw [mem_bitSet, testBit_two_mul_add_one] at hv ⊢
        split_ifs at hv ⊢ with hv0
        · rfl
        · exact (hpb (v.val - 1) (by omega)).1 hv
      · intro p₁ hp₁ p₂ hp₂ hEq
        rw [Finset.mem_coe, List.mem_toFinset] at hp₁ hp₂
        have h1 := (submaskPairs_spec 8 m p₁ hp₁).1
        have h2 := (submaskPairs_spec 8 m p₂ hp₂).1
        have hfst : p₁.1 = p₂.1 := bitSet_inj_256 h1 h2 hEq
        have hsnd : p₁.2 = p₂.2 := by
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases hj : j < 8
          · have b1 := ((submaskPairs_spec 8 m p₁ hp₁).2.2 j hj).2
            have b2 := ((submaskPairs_spec 8 m p₂ hp₂).2.2 j hj).2
            rw [hfst] at b1
            cases h1j : Nat.testBit p₁.2 j <;> cases h2j : Nat.testBit p₂.2 j
            · rfl
            · exfalso; have := b2.mp h2j; rw [← b1] at this; exact Bool.false_ne_true (h1j.symm.trans this)
            · exfalso; have := b1.mp h1j; rw [← b2] at this; exact Bool.false_ne_true (h2j.symm.trans this)
            · rfl
          · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 (submaskPairs_spec 8 m p₁ hp₁).2.1 hj),
                Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 (submaskPairs_spec 8 m p₂ hp₂).2.1 hj)]
        exact Prod.ext hfst hsnd
      · intro T hT
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hT
        let P : ℕ → Prop := fun k => if hk : k < 8 then (⟨k + 1, by omega⟩ : Fin 9) ∈ T else False
        let s : ℕ := ∑ j ∈ Finset.range 8, if P j then 2 ^ j else 0
        have hs_lt : s < 2 ^ 8 := by
          calc s ≤ ∑ j ∈ Finset.range 8, 2 ^ j :=
                Finset.sum_le_sum fun j _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
            _ < 2 ^ 8 := by decide
        have hs_bit : ∀ (j : ℕ) (hj : j < 8),
            (Nat.testBit s j = true ↔ (⟨j + 1, by omega⟩ : Fin 9) ∈ T) := by
          intro j hj
          have hsum_bit : ∀ n (P : ℕ → Prop) [DecidablePred P] (i : ℕ), i < n →
              (Nat.testBit (∑ k ∈ Finset.range n, if P k then 2 ^ k else 0) i = true ↔ P i) := by
            intro n P _
            induction n with
            | zero => intro i hi; omega
            | succ n ihn =>
              intro i hi
              rw [Finset.sum_range_succ]
              have hlt_n : (∑ k ∈ Finset.range n, if P k then 2 ^ k else 0) < 2 ^ n := by
                have hle : (∑ k ∈ Finset.range n, if P k then 2 ^ k else 0) ≤
                    ∑ k ∈ Finset.range n, 2 ^ k :=
                  Finset.sum_le_sum fun k _ => by split_ifs; exact le_refl _; exact Nat.zero_le _
                have hgeo : ∀ r, ∑ k ∈ Finset.range r, 2 ^ k + 1 = 2 ^ r := by
                  intro r
                  induction r with
                  | zero => simp
                  | succ r ihr => rw [Finset.sum_range_succ, Nat.pow_succ]; omega
                have := hgeo n
                omega
              split_ifs with hPn
              · rw [testBit_add_two_pow hlt_n i]
                by_cases hin : i = n
                · subst hin; simp [hPn]
                · simp [hin, ihn i (by omega)]
              · rw [Nat.add_zero]
                by_cases hin : i = n
                · subst hin; simp [Nat.testBit_lt_two_pow hlt_n, hPn]
                · exact ihn i (by omega)
          exact (hsum_bit 8 P j hj).trans (by simp [P, hj])
        have hsub_s : ∀ j, j < 8 → Nat.testBit s j = true → Nat.testBit m j = true := by
          intro j hj hbj
          have hmemT := (hs_bit j hj).mp hbj
          have hmemM := hT.1 hmemT
          rw [mem_bitSet, testBit_two_mul_add_one] at hmemM
          simpa using hmemM
        rcases submaskPairs_complete 8 m s hs_lt hsub_s with ⟨d, hd⟩
        refine ⟨(s, d), List.mem_toFinset.mpr hd, ?_⟩
        ext v
        rw [mem_bitSet, testBit_two_mul_add_one]
        by_cases hv0 : v.val = 0
        · have hv : v = 0 := Fin.ext hv0
          subst hv
          simp [hT.2]
        · simp only [hv0, ↓reduceIte]
          have hv' : v.val - 1 < 8 := by omega
          have heq : (⟨v.val - 1 + 1, by omega⟩ : Fin 9) = v := Fin.ext (by dsimp; omega)
          rw [hs_bit (v.val - 1) hv', heq]
      · intro p hp
        rw [List.mem_toFinset] at hp
        rcases submaskPairs_spec 8 m p hp with ⟨_, hp2, hpb⟩
        have hsdiff : bitSet (m * 2 + 1) \ bitSet (p.1 * 2 + 1) = bitSet (p.2 * 2) := by
          ext v
          simp only [Finset.mem_sdiff, mem_bitSet, testBit_two_mul_add_one, testBit_two_mul]
          by_cases hv0 : v.val = 0
          · simp [hv0]
          · simp only [hv0, ↓reduceIte]
            have := (hpb (v.val - 1) (by omega)).2
            cases h1 : Nat.testBit m (v.val - 1) <;>
            cases h2 : Nat.testBit p.1 (v.val - 1) <;>
            cases h3 : Nat.testBit p.2 (v.val - 1) <;>
            simp_all
        rw [hsdiff, edgesIn_bitSet_card, pow2eTree_eq (p.2 * 2) (by omega)]
    rw [hsum_eq] at hident
    have hm_mem : (m, 0) ∈ submaskPairs 8 m := by
      rcases submaskPairs_complete 8 m m hm (fun _ _ h => h) with ⟨d, hd⟩
      have hd0 : d = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < 8
        · have := ((submaskPairs_spec 8 m (m, d) hd).2.2 j hj).2
          cases hmj : Nat.testBit m j <;> simp_all
        · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 (submaskPairs_spec 8 m (m, d) hd).2.1 hj),
              Nat.zero_testBit]
      rwa [hd0] at hd
    have hsplit : ∀ (f : ℕ × ℕ → ℕ),
        ((submaskPairs 8 m).map f).sum =
        f (m, 0) + (((submaskPairs 8 m).erase (m, 0)).map f).sum := by
      intro f
      have hperm := List.perm_cons_erase hm_mem
      rw [(hperm.map f).sum_eq, List.map_cons, List.sum_cons]
    have hp0 : pow2eTree.get 0 = 1 := pow2eTree_zero
    generalize cTree.get = cGet at ih hdp ⊢
    generalize pow2eTree.get = pGet at hident hdp hp0
    have hrest :
        (((submaskPairs 8 m).erase (m, 0)).map fun p =>
          (connOn (bitSet (p.1 * 2 + 1))).card * pGet (p.2 * 2)).sum =
        (((submaskPairs 8 m).erase (m, 0)).map fun p =>
          cGet (0 + p.1) * pGet ((0 + p.2) * 2)).sum := by
      congr 1
      apply List.map_congr_left
      intro p hp
      have hp_mem : p ∈ submaskPairs 8 m := List.mem_of_mem_erase hp
      have hne : p ≠ (m, 0) := fun h => by
        subst h
        exact (List.nodup_cons.mp ((List.perm_cons_erase hm_mem).nodup_iff.mp hnodup_p)).1 hp
      have hle : p.1 ≤ m := le_of_testBit_imp (submaskPairs_spec 8 m p hp_mem).1 hm
        (fun j hj => (submaskPairs_spec 8 m p hp_mem).2.2 j hj |>.1)
      have hlt : p.1 < m := by
        by_contra hge
        have hpeq : p.1 = m := by omega
        have hp2 : p.2 = 0 := by
          apply Nat.eq_of_testBit_eq
          intro j
          by_cases hj : j < 8
          · have := ((submaskPairs_spec 8 m p hp_mem).2.2 j hj).2
            rw [hpeq] at this
            cases hmj : Nat.testBit m j <;> simp_all
          · rw [Nat.testBit_lt_two_pow (lt_two_pow_of_lt_256 (submaskPairs_spec 8 m p hp_mem).2.1 hj),
                Nat.zero_testBit]
        exact hne (Prod.ext hpeq hp2)
      rw [Nat.zero_add, Nat.zero_add, ih p.1 hlt (by omega)]
    have hident' := (hsplit (fun p => (connOn (bitSet (p.1 * 2 + 1))).card * pGet (p.2 * 2))).symm.trans hident
    have hdp' := (hsplit (fun p => cGet (0 + p.1) * pGet ((0 + p.2) * 2))).symm.trans hdp
    dsimp only at hident' hdp'
    rw [Nat.zero_add, Nat.zero_add, Nat.zero_mul, hp0, Nat.mul_one] at hdp'
    rw [Nat.zero_mul, hp0, Nat.mul_one, hrest] at hident'
    exact Nat.add_right_cancel (hident'.trans hdp'.symm)

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨?_, weissSpanning_ncard⟩
  rw [connOn_univ_ncard]
  have huniv : (Finset.univ : Finset (Fin 9)) = bitSet (255 * 2 + 1) := by
    ext v
    simp only [Finset.mem_univ, mem_bitSet, true_iff]
    have h9 : ∀ w : Fin 9, (255 * 2 + 1).testBit w.val = true := by decide
    exact h9 v
  rw [huniv, connOn_bitSet_eq 255 (by omega), cTree_top]
