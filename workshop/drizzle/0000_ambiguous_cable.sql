CREATE TABLE `lessons` (
	`id` text PRIMARY KEY NOT NULL,
	`author` text NOT NULL,
	`stage` text NOT NULL,
	`lesson` text NOT NULL,
	`feedback` text DEFAULT '' NOT NULL,
	`version` integer NOT NULL,
	`changed` integer NOT NULL
);
--> statement-breakpoint
CREATE INDEX `lessons_stage` ON `lessons` (`stage`,`changed`);--> statement-breakpoint
CREATE INDEX `lessons_author` ON `lessons` (`author`,`changed`);